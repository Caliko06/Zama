"""Portable supervisor watchdog + Lean RSS/timeout guard (macOS & Linux)."""
from __future__ import annotations

import fcntl
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import IO, Any

from .config import Config
from .race import EventLog


def parse_etime_seconds(etime: str) -> int:
    """Parse `ps` etime (`[[dd-]hh:]mm:ss`) into total seconds."""
    s = etime.strip()
    days = 0
    if "-" in s:
        d_str, s = s.split("-", 1)
        days = int(d_str)
    parts = [int(p) for p in s.split(":")]
    if len(parts) == 2:
        return days * 86400 + parts[0] * 60 + parts[1]
    if len(parts) == 3:
        return days * 86400 + parts[0] * 3600 + parts[1] * 60 + parts[2]
    return 0


def guard_lean_processes(
    max_rss_mb: int = 13312,
    max_secs: int = 420,
    events: EventLog | None = None,
    dry_run: bool = False,
    scope_substr: str | None = None,
) -> list[tuple[int, str]]:
    """Inspect running `lean` processes; kill any exceeding RSS or elapsed caps.

    When `scope_substr` is set, only processes whose full command line contains
    `scope_substr` are eligible (prevents killing unrelated Lean processes such as
    an active Shipping pipeline or interactive editor).
    """
    killed: list[tuple[int, str]] = []
    try:
        out = subprocess.check_output(
            ["ps", "-eo", "pid=,rss=,etime=,args="],
            text=True,
            timeout=5,
        )
    except Exception:
        return killed

    for line in out.splitlines():
        parts = line.strip().split(None, 3)
        if len(parts) < 4:
            continue
        pid_s, rss_kb_s, etime_s, args = parts
        base = os.path.basename(args.split(None, 1)[0])
        if base != "lean":
            continue
        if scope_substr and scope_substr not in args:
            continue
        try:
            pid = int(pid_s)
            rss_mb = int(rss_kb_s) // 1024
            age_s = parse_etime_seconds(etime_s)
        except ValueError:
            continue

        reason = ""
        if rss_mb > max_rss_mb:
            reason = f"rss={rss_mb}MB > {max_rss_mb}MB"
        elif age_s > max_secs:
            reason = f"age={age_s}s > {max_secs}s"

        if reason:
            if not dry_run:
                try:
                    os.kill(pid, signal.SIGTERM)
                except ProcessLookupError:
                    continue
            killed.append((pid, reason))
            if events is not None:
                events.emit(
                    worker="grd",
                    unit_id=f"pid-{pid}",
                    solver="lean-guard",
                    phase="guard",
                    status="killed" if not dry_run else "would_kill",
                    elapsed_s=float(age_s),
                    detail=reason,
                )
    return killed


def _has_live_process_named(name: str) -> bool:
    try:
        res = subprocess.run(["pgrep", "-x", name], capture_output=True, text=True, timeout=3)
        return res.returncode == 0
    except Exception:
        return True  # fail safe: assume live so we never delete an active lock


def recover_stuck_state(
    cfg: Config,
    *,
    events: EventLog | None = None,
    dry_run: bool = False,
    max_git_lock_s: int = 60,
    max_pnp_secs: int = 420,
    max_solver_secs: int = 240,
) -> list[str]:
    """Mechanical self-healing (stuckguard): clear stale git locks and kill hung pnp.sh / solver workers.

    Strictly scoped to `cfg.pnp_repo`, `cfg.runs_dir`, and `cfg.root / 'solvers'` so unrelated
    processes or repositories are never touched.
    """
    actions: list[str] = []
    now = time.time()

    # 1. Stale .git/index.lock (>max_git_lock_s with no active git process)
    lock_candidates: list[Path] = [cfg.pnp_repo / ".git" / "index.lock"]
    worktrees_dir = cfg.pnp_repo / ".git" / "worktrees"
    if worktrees_dir.is_dir():
        for wt in worktrees_dir.iterdir():
            if wt.is_dir():
                lock_candidates.append(wt / "index.lock")
    if not _has_live_process_named("git"):
        for lk in lock_candidates:
            if not lk.is_file():
                continue
            try:
                age = int(now - lk.stat().st_mtime)
            except OSError:
                continue
            if age > max_git_lock_s:
                if not dry_run:
                    try:
                        lk.unlink()
                    except OSError:
                        continue
                msg = f"unlock_git:{lk} age={age}s"
                actions.append(msg)
                if events is not None:
                    events.emit(
                        worker="grd",
                        unit_id="git-lock",
                        solver="stuckguard",
                        phase="guard",
                        status="recovered" if not dry_run else "would_recover",
                        elapsed_s=float(age),
                        detail=msg,
                    )

    # 2. Hung tools/pnp.sh (>max_pnp_secs) & runaway native solvers (>max_solver_secs)
    pnp_scope = str(cfg.pnp_repo)
    solver_scope = str(cfg.root / "solvers")
    try:
        out = subprocess.check_output(["ps", "-eo", "pid=,etime=,args="], text=True, timeout=5)
    except Exception:
        return actions

    for line in out.splitlines():
        parts = line.strip().split(None, 2)
        if len(parts) < 3:
            continue
        pid_s, etime_s, args = parts
        try:
            pid = int(pid_s)
            age_s = parse_etime_seconds(etime_s)
        except ValueError:
            continue

        kind = ""
        if "tools/pnp.sh" in args and pnp_scope in args and age_s > max_pnp_secs:
            kind = f"hung_pnp age={age_s}s"
        elif solver_scope in args and age_s > max_solver_secs:
            kind = f"hung_solver age={age_s}s"

        if not kind:
            continue
        if not dry_run:
            try:
                os.kill(pid, signal.SIGTERM)
            except ProcessLookupError:
                continue
        msg = f"kill_pid={pid} {kind}"
        actions.append(msg)
        if events is not None:
            events.emit(
                worker="grd",
                unit_id=f"pid-{pid}",
                solver="stuckguard",
                phase="guard",
                status="killed" if not dry_run else "would_kill",
                elapsed_s=float(age_s),
                detail=kind,
            )
    return actions


@dataclass
class ManagedProc:
    name: str
    cmd: list[str]
    proc: subprocess.Popen[str] | None = None
    restarts: int = 0
    last_start: float = 0.0
    next_restart_at: float = 0.0
    backoff_s: float = 0.0


class Supervisor:
    """Keeps race + optional distill alive and runs the Lean guard on a fixed cadence."""

    def __init__(
        self,
        cfg: Config,
        *,
        workers: int = 4,
        lean_slots: int = 1,
        submit_slots: int = 1,
        submit: bool = False,
        enable_autoprobe: bool = True,
        enable_distill: bool = True,
        max_rss_mb: int = 13312,
        max_lean_secs: int = 420,
    ) -> None:
        self.cfg = cfg
        self.max_rss_mb = int(os.environ.get("ZAMA_MAX_RSS_MB") or max_rss_mb)
        self.max_lean_secs = int(os.environ.get("ZAMA_MAX_LEAN_SECS") or max_lean_secs)
        self.events = EventLog(cfg.runs_dir / "events.jsonl")
        self.pids_path = cfg.runs_dir / "pids.json"
        self.lock_path = cfg.runs_dir / ".supervisor.lock"
        self._lock_fp: IO[str] | None = None
        self._stop = False

        zama_cli = str(cfg.root / "zama")
        race_cmd = [
            sys.executable, zama_cli, "race",
            "--workers", str(workers),
            "--lean-slots", str(lean_slots),
            "--submit-slots", str(submit_slots),
        ]
        if submit:
            race_cmd.append("--submit")

        self.managed: list[ManagedProc] = [ManagedProc("race", race_cmd)]
        if enable_autoprobe:
            self.managed.append(ManagedProc("autoprobe", [sys.executable, zama_cli, "autoprobe"]))
        self.managed.append(ManagedProc("triage", [sys.executable, zama_cli, "triage"]))
        if enable_distill and cfg.ai_providers:
            self.managed.append(ManagedProc("distill", [sys.executable, zama_cli, "distill"]))

    def _write_pids(self) -> None:
        self.pids_path.parent.mkdir(parents=True, exist_ok=True)
        data = {
            m.name: {"pid": m.proc.pid if m.proc and m.proc.poll() is None else None, "restarts": m.restarts}
            for m in self.managed
        }
        tmp = self.pids_path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp, self.pids_path)

    def start_all(self) -> None:
        log_dir = self.cfg.runs_dir / "logs"
        log_dir.mkdir(parents=True, exist_ok=True)
        now = time.monotonic()
        for m in self.managed:
            if m.proc is None or m.proc.poll() is not None:
                if now < m.next_restart_at:
                    continue
                log_f = (log_dir / f"{m.name}.log").open("a", encoding="utf-8")
                m.proc = subprocess.Popen(m.cmd, cwd=str(self.cfg.root), stdout=log_f, stderr=subprocess.STDOUT, text=True)
                m.last_start = now
                self.events.emit(
                    worker="sup",
                    unit_id=m.name,
                    solver="watchdog",
                    phase="watch",
                    status="started",
                    detail=f"pid={m.proc.pid} restarts={m.restarts}",
                )
        self._write_pids()

    def tick(self) -> None:
        now = time.monotonic()
        for m in self.managed:
            if m.proc is not None and m.proc.poll() is not None:
                rc = m.proc.returncode
                m.restarts += 1
                uptime = now - m.last_start
                # Exponential backoff (1s -> 2s -> 4s ... max 30s) if child crash-loops (<10s uptime)
                if uptime < 10.0:
                    m.backoff_s = min(30.0, max(1.0, m.backoff_s * 2.0))
                else:
                    m.backoff_s = 0.0
                m.next_restart_at = now + m.backoff_s
                self.events.emit(
                    worker="sup",
                    unit_id=m.name,
                    solver="watchdog",
                    phase="watch",
                    status="restarting",
                    detail=f"exited rc={rc}, restart #{m.restarts} backoff={m.backoff_s:.0f}s",
                )
                m.proc = None
        self.start_all()
        guard_lean_processes(
            self.max_rss_mb,
            self.max_lean_secs,
            events=self.events,
            scope_substr=str(self.cfg.runs_dir),
        )
        recover_stuck_state(self.cfg, events=self.events)
        self._auto_flush()

    def _auto_flush(self) -> None:
        """Release stealth-staged proofs by itself: burst when ZAMA_FLUSH_BURST are staged or
        the oldest has waited ZAMA_FLUSH_HOLD_MIN minutes. No human step, never blocks the loop."""
        flusher = getattr(self, "_flusher", None)
        if flusher is not None and flusher.poll() is None:
            return
        metas = list((self.cfg.runs_dir / "staged").glob("*/*/meta.json"))
        if not metas:
            return
        burst = int(os.environ.get("ZAMA_FLUSH_BURST", "5") or "5")
        hold_s = float(os.environ.get("ZAMA_FLUSH_HOLD_MIN", "30") or "30") * 60.0
        oldest = time.time() - min(p.stat().st_mtime for p in metas)
        if len(metas) < burst and oldest < hold_s:
            return
        self._flusher = subprocess.Popen(
            [sys.executable, str(self.cfg.root / "zama"), "flush"],
            cwd=str(self.cfg.root),
            stdout=open(self.cfg.runs_dir / "flush.log", "a"),
            stderr=subprocess.STDOUT,
        )
        self.events.emit(worker="sup", unit_id="staged", solver="flush", phase="submit", status="burst",
                         detail=f"{len(metas)} staged, oldest {oldest / 60:.0f} min")

    def stop_all(self) -> None:
        self._stop = True
        for m in self.managed:
            if m.proc is not None and m.proc.poll() is None:
                m.proc.terminate()
        for m in self.managed:
            if m.proc is not None:
                try:
                    m.proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    m.proc.kill()
        self._write_pids()

    def acquire_lock(self) -> bool:
        """Acquire exclusive non-blocking flock so only one Supervisor runs per runs_dir."""
        self.lock_path.parent.mkdir(parents=True, exist_ok=True)
        fp = self.lock_path.open("a+", encoding="utf-8")
        try:
            fcntl.flock(fp.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            fp.close()
            return False
        fp.seek(0)
        fp.truncate()
        fp.write(f"{os.getpid()}\n")
        fp.flush()
        self._lock_fp = fp
        return True

    def release_lock(self) -> None:
        if self._lock_fp is not None:
            try:
                fcntl.flock(self._lock_fp.fileno(), fcntl.LOCK_UN)
                self._lock_fp.close()
            except OSError:
                pass
            self._lock_fp = None

    def run_forever(self, interval_s: float = 5.0) -> int:
        if not self.acquire_lock():
            print(f"[watch] supervisor already running (lock held: {self.lock_path})", file=sys.stderr)
            return 0

        def _sig(_signum: int, _frame: object) -> None:
            self._stop = True

        signal.signal(signal.SIGINT, _sig)
        signal.signal(signal.SIGTERM, _sig)
        self.start_all()
        try:
            while not self._stop:
                time.sleep(interval_s)
                if not self._stop:
                    self.tick()
        finally:
            self.stop_all()
            self.release_lock()
        return 0


def is_supervisor_running(cfg: Config) -> bool:
    """Return True if a Supervisor currently holds runs/.supervisor.lock."""
    lock_path = cfg.runs_dir / ".supervisor.lock"
    if not lock_path.is_file():
        return False
    fp = lock_path.open("a+", encoding="utf-8")
    try:
        fcntl.flock(fp.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.flock(fp.fileno(), fcntl.LOCK_UN)
        return False
    except BlockingIOError:
        return True
    finally:
        fp.close()


START_OPTS = "start_opts.json"


def save_start_opts(cfg: Config, **opts: Any) -> None:
    """Remember the options `zama ship` was opened with; the TUI's start key uses them."""
    cfg.runs_dir.mkdir(parents=True, exist_ok=True)
    (cfg.runs_dir / START_OPTS).write_text(json.dumps(opts), encoding="utf-8")


def start_from_tui(cfg: Config) -> bool:
    """The only way Zama starts working: a keypress inside the TUI. Returns True if newly started."""
    try:
        opts = json.loads((cfg.runs_dir / START_OPTS).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        opts = {}
    keep = {"workers", "lean_slots", "submit_slots", "submit", "enable_autoprobe", "enable_distill"}
    return ensure_supervisor_running(cfg, **{k: v for k, v in opts.items() if k in keep})


def ensure_supervisor_running(
    cfg: Config,
    *,
    workers: int = 4,
    lean_slots: int = 2,
    submit_slots: int = 1,
    submit: bool = False,
    enable_autoprobe: bool = True,
    enable_distill: bool = True,
    wait_s: float = 2.0,
) -> bool:
    """Start detached `zama watch` if not already running. Returns True if newly started."""
    if is_supervisor_running(cfg):
        return False
    log_dir = cfg.runs_dir / "logs"
    log_dir.mkdir(parents=True, exist_ok=True)
    cmd = [
        sys.executable,
        str(cfg.root / "zama"),
        "watch",
        "--workers", str(workers),
        "--lean-slots", str(lean_slots),
        "--submit-slots", str(submit_slots),
    ]
    if submit:
        cmd.append("--submit")
    if not enable_autoprobe:
        cmd.append("--no-autoprobe")
    if not enable_distill:
        cmd.append("--no-distill")
    # On macOS, wrap detached supervisor with `caffeinate -is` so overnight runs never sleep.
    if sys.platform == "darwin" and os.environ.get("ZAMA_NO_CAFFEINATE", "0") != "1":
        caf = shutil.which("caffeinate")
        if caf:
            cmd = [caf, "-is", *cmd]
    log_f = (log_dir / "supervisor.log").open("a", encoding="utf-8")
    subprocess.Popen(
        cmd,
        cwd=str(cfg.root),
        env={**os.environ, "ZAMA_ARMED": "1"},  # `zama watch` refuses to run without it
        stdin=subprocess.DEVNULL,
        stdout=log_f,
        stderr=subprocess.STDOUT,
        start_new_session=True,
    )
    deadline = time.monotonic() + wait_s
    while time.monotonic() < deadline:
        if is_supervisor_running(cfg):
            break
        time.sleep(0.05)
    return True


def stop_supervisor(cfg: Config, *, timeout_s: float = 5.0) -> tuple[bool, str]:
    """Gracefully stop the running single-instance Supervisor via PID in runs/.supervisor.lock."""
    lock_path = cfg.runs_dir / ".supervisor.lock"
    if not is_supervisor_running(cfg):
        return False, "supervisor not running"
    try:
        pid = int(lock_path.read_text(encoding="utf-8").strip())
    except Exception:
        return False, f"invalid lockfile {lock_path}"
    try:
        os.kill(pid, signal.SIGTERM)
    except ProcessLookupError:
        return False, f"pid {pid} already gone"
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if not is_supervisor_running(cfg):
            _cleanup_scoped_lean(cfg)
            return True, f"stopped supervisor pid={pid}"
        time.sleep(0.1)
    try:
        os.kill(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    _cleanup_scoped_lean(cfg)
    return True, f"force-stopped supervisor pid={pid}"


def _cleanup_scoped_lean(cfg: Config) -> None:
    """Kill any orphan lean processes scoped strictly to cfg.runs_dir."""
    scope = str(cfg.runs_dir)
    if not scope:
        return
    try:
        subprocess.run(
            ["pkill", "-f", f"lean .*{scope}"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=5,
        )
    except Exception:
        pass
