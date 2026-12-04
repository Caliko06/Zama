"""Multi-node SSH fleet manager with deterministic work partitioning."""
from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import secrets
import shlex
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path

from .registry import SolveResult
from .upstream import CommandResult


@dataclass(frozen=True)
class FleetNode:
    name: str
    target: str  # "local" or SSH destination (e.g. "user@host" or "ssh://user@host:2222")
    port: int = 22
    weight: int = 1

    @property
    def is_local(self) -> bool:
        return self.target == "local"

    def _mux_opts(self) -> list[str]:
        opts = [
            "-o", "BatchMode=yes",
            "-o", "ConnectTimeout=5",
            "-o", "ControlMaster=auto",
            "-o", "ControlPath=/tmp/zama_ssh_%C",
            "-o", "ControlPersist=300",
        ]
        key = os.environ.get("ZAMA_SSH_KEY", "").strip()
        if key:
            kp = Path(key).expanduser()
            if kp.is_file():
                opts += ["-i", str(kp)]
        return opts

    def ssh_args(self) -> list[str]:
        args = ["ssh", *self._mux_opts()]
        if self.port != 22:
            args += ["-p", str(self.port)]
        args.append(self.target)
        return args

    def scp_args(self) -> list[str]:
        args = ["scp", "-q", *self._mux_opts()]
        if self.port != 22:
            args += ["-P", str(self.port)]
        return args


def parse_fleet_spec(spec: str, fallback_remote: str = "") -> list[FleetNode]:
    """Parse ZAMA_FLEET (e.g. 'local:2,air@10.0.0.2:4,root@pod:24566:8') into FleetNodes.

    Always ensures at least one node (defaults to local if empty). Backwards-compatible
    with single-host ZAMA_REMOTE_WORKER.
    """
    raw = (spec or "").strip()
    if not raw:
        nodes = [FleetNode("local", "local", weight=1)]
        if fallback_remote.strip():
            nodes.append(FleetNode("remote-1", fallback_remote.strip(), weight=1))
        return nodes

    nodes: list[FleetNode] = []
    for idx, item in enumerate(raw.split(","), 1):
        tok = item.strip()
        if not tok:
            continue
        if tok.lower() == "local":
            nodes.append(FleetNode("local", "local", weight=1))
            continue
        if tok.lower().startswith("local:"):
            w = max(1, int(tok.split(":", 1)[1]))
            nodes.append(FleetNode("local", "local", weight=w))
            continue

        # Support host, host:weight, host:port:weight
        parts = tok.split(":")
        target = parts[0]
        port = 22
        weight = 1
        if len(parts) == 2:
            val = int(parts[1])
            if val > 64:
                port = val
            else:
                weight = max(1, val)
        elif len(parts) >= 3:
            port = int(parts[1])
            weight = max(1, int(parts[2]))

        label = target.split("@")[-1].split(".")[0] or f"node-{idx}"
        nodes.append(FleetNode(label, target, port=port, weight=weight))

    return nodes or [FleetNode("local", "local", weight=1)]


def select_node(nodes: list[FleetNode], unit_id: str) -> FleetNode:
    """Deterministically assign a unit_id to a fleet node proportional to node weight."""
    if not nodes:
        return FleetNode("local", "local", weight=1)
    ring: list[FleetNode] = []
    for n in nodes:
        ring.extend([n] * max(1, n.weight))
    digest = int(hashlib.sha256(unit_id.encode("utf-8")).hexdigest()[:8], 16)
    return ring[digest % len(ring)]




class FleetHealth:
    """Tracks temporary cooldowns for unresponsive SSH nodes so workers never stall on dead hosts."""

    def __init__(self, cooldown_s: float = 60.0) -> None:
        self.cooldown_s = cooldown_s
        self._down_until: dict[str, float] = {}

    def mark_down(self, node: FleetNode, now: float | None = None) -> None:
        if node.is_local:
            return
        ts = time.monotonic() if now is None else now
        self._down_until[node.target] = ts + self.cooldown_s

    def is_healthy(self, node: FleetNode, now: float | None = None) -> bool:
        if node.is_local:
            return True
        ts = time.monotonic() if now is None else now
        return ts >= self._down_until.get(node.target, 0.0)

    def select_healthy_node(self, nodes: list[FleetNode], unit_id: str, now: float | None = None) -> FleetNode:
        healthy = [n for n in nodes if self.is_healthy(n, now=now)]
        return select_node(healthy or nodes, unit_id)


def probe_node(node: FleetNode, timeout_s: int = 6) -> tuple[bool, str]:
    if node.is_local:
        try:
            load = ", ".join(f"{x:.2f}" for x in __import__("os").getloadavg())
            return True, f"local load=({load})"
        except Exception:
            return True, "local ok"
    try:
        proc = subprocess.run(
            [*node.ssh_args(), "uptime"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode == 0:
            return True, proc.stdout.strip()[:100]
        return False, (proc.stderr.strip() or f"rc={proc.returncode}")[:100]
    except Exception as exc:
        return False, str(exc)[:100]


_REMOTE_LEAN_ENV_LOCK = threading.Lock()
_REMOTE_LEAN_ENV_CACHE: dict[tuple[str, str], tuple[str, str]] = {}


def _resolve_remote_lean_script(lean_dir_expr: str) -> str:
    """Build remote shell script to resolve (lean_bin, LEAN_PATH) cleanly even if lake env fails on symlinks."""
    return (
        'export PATH="$HOME/bin:$HOME/.local/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:$PATH"; '
        f'cd {lean_dir_expr} || exit 1; '
        'if out=$(lake env sh -c \'printf "%s\\n%s\\n" "$(command -v lean)" "$LEAN_PATH"\' 2>/dev/null); then '
        '  lb=$(printf "%s\\n" "$out" | sed -n "1p"); lp=$(printf "%s\\n" "$out" | sed -n "2p"); '
        '  if [ -n "$lb" ] && [ -n "$lp" ]; then printf "%s\\n%s\\n" "$lb" "$lp"; exit 0; fi; '
        'fi; '
        'python3 - <<\'PY\'\n'
        'import os, shutil, subprocess, sys\n'
        'lb = ""\n'
        'p = subprocess.run(["elan", "which", "lean"], capture_output=True, text=True)\n'
        'if p.returncode == 0 and p.stdout.strip() and os.path.isfile(p.stdout.strip()):\n'
        '    lb = p.stdout.strip()\n'
        'if not lb or not os.path.isfile(lb):\n'
        '    lb = shutil.which("lean") or ""\n'
        'if not lb or not os.path.isfile(lb):\n'
        '    sys.exit(1)\n'
        'parts = []\n'
        'bl = os.path.realpath(".lake/build/lib/lean")\n'
        'if os.path.isdir(bl):\n'
        '    parts.append(bl)\n'
        'pr = os.path.realpath(".lake/packages")\n'
        'if os.path.isdir(pr):\n'
        '    for pkg in sorted(os.listdir(pr)):\n'
        '        pl = os.path.join(pr, pkg, ".lake/build/lib/lean")\n'
        '        if os.path.isdir(pl):\n'
        '            parts.append(pl)\n'
        'tc = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(lb))), "lib", "lean")\n'
        'if os.path.isdir(tc):\n'
        '    parts.append(tc)\n'
        'if not parts:\n'
        '    sys.exit(1)\n'
        'print(lb)\n'
        'print(":".join(dict.fromkeys(parts)))\n'
        'PY'
    )


def resolve_remote_lean_env(
    node: FleetNode,
    remote_repo: str,
    timeout_s: int = 25,
) -> tuple[str, str] | None:
    """Resolve and cache remote (lean_bin, LEAN_PATH) over muxed SSH."""
    if node.is_local or not remote_repo:
        return None
    clean_repo = remote_repo.rstrip("/")
    key = (node.target, clean_repo)
    with _REMOTE_LEAN_ENV_LOCK:
        if key in _REMOTE_LEAN_ENV_CACHE:
            return _REMOTE_LEAN_ENV_CACHE[key]
    if clean_repo == "~":
        lean_dir_expr = '"$HOME/lean"'
    elif clean_repo.startswith("~/"):
        lean_dir_expr = f'"$HOME/"{shlex.quote(clean_repo[2:] + "/lean")}'
    else:
        lean_dir_expr = shlex.quote(f"{clean_repo}/lean")
    cmd = _resolve_remote_lean_script(lean_dir_expr)
    try:
        proc = subprocess.run(
            [*node.ssh_args(), cmd],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        if proc.returncode == 0 and len(lines) >= 2 and lines[0].startswith("/"):
            val = (lines[0], lines[1])
            with _REMOTE_LEAN_ENV_LOCK:
                _REMOTE_LEAN_ENV_CACHE[key] = val
            return val
    except Exception:
        pass
    return None


def probe_remote_lean(node: FleetNode, remote_repo: str, timeout_s: int = 20) -> tuple[bool, str]:
    """Probe remote Lean toolchain + LEAN_PATH readiness for a FleetNode."""
    if node.is_local:
        return False, "local node"
    res = resolve_remote_lean_env(node, remote_repo, timeout_s=timeout_s)
    if res is None:
        return False, f"remote lean env failed ({remote_repo}/lean)"
    lean_bin, lp = res
    return True, f"lean={lean_bin} ({len(lp.split(':'))} paths)"


_REMOTE_CHECK_LEAN_PY = (
    "import fcntl, hashlib, os, pathlib, re, signal, subprocess, sys, tempfile, time\n"
    "proof, lean_dir_raw, lean_bin, mem_mb, helper_to_s, lean_to_s, run_tag = sys.argv[1:8]\n"
    "helper_to, lean_to = float(helper_to_s), float(lean_to_s)\n"
    "lean_dir = pathlib.Path(os.path.expanduser(lean_dir_raw)).resolve()\n"
    "prebuilt_root = lean_dir / '.lake' / 'build' / 'lib' / 'lean'\n"
    "digest = hashlib.sha1(str(lean_dir).encode('utf-8')).hexdigest()[:12]\n"
    "overlay_root = pathlib.Path(tempfile.gettempdir()) / f'zama_oleans_{digest}'\n"
    "run_env = dict(os.environ)\n"
    "existing_lp = [p for p in run_env.get('LEAN_PATH', '').split(':') if p]\n"
    "run_env['LEAN_PATH'] = ':'.join(dict.fromkeys([str(overlay_root), *existing_lp]))\n"
    "imp_re = re.compile(r'^\\s*import\\s+(PEqualNP\\.[A-Za-z0-9_.]+)', re.M)\n"
    "def safe_mt(p):\n"
    "  try:\n"
    "    return p.stat().st_mtime if p.is_file() else None\n"
    "  except OSError:\n"
    "    return None\n"
    "def run_killed(cmd, timeout_val):\n"
    "  p = subprocess.Popen(cmd, cwd=str(lean_dir), env=run_env, start_new_session=True)\n"
    "  try:\n"
    "    return p.wait(timeout=max(1.0, timeout_val))\n"
    "  except subprocess.TimeoutExpired:\n"
    "    try: os.killpg(p.pid, signal.SIGKILL)\n"
    "    except OSError: pass\n"
    "    try: p.wait(timeout=5)\n"
    "    except Exception: pass\n"
    "    return 124\n"
    "try:\n"
    "  overlay_root.mkdir(parents=True, exist_ok=True)\n"
    "  lfh = open(overlay_root / '.build.lock', 'a+', encoding='utf-8')\n"
    "except OSError as exc:\n"
    "  sys.stderr.write(f'remote olean overlay error: {exc}\\n')\n"
    "  sys.exit(1)\n"
    "try:\n"
    "  fcntl.flock(lfh.fileno(), fcntl.LOCK_EX)\n"
    "  memo, visiting, order = {}, set(), []\n"
    "  def visit(mod):\n"
    "    if mod in memo: return memo[mod]\n"
    "    if mod in visiting or mod.startswith('PEqualNP.Outside.'): return False, 0.0\n"
    "    visiting.add(mod)\n"
    "    rel = pathlib.Path(*mod.split('.'))\n"
    "    sr = lean_dir / rel.with_suffix('.lean')\n"
    "    ol_ov = overlay_root / rel.with_suffix('.olean')\n"
    "    ol_pb = prebuilt_root / rel.with_suffix('.olean')\n"
    "    ov_mt = safe_mt(ol_ov)\n"
    "    pb_mt = safe_mt(ol_pb)\n"
    "    if ov_mt is not None and pb_mt is not None and pb_mt > ov_mt:\n"
    "      try: ol_ov.unlink()\n"
    "      except OSError: pass\n"
    "      ov_mt = None\n"
    "    active_mt = ov_mt if ov_mt is not None else pb_mt\n"
    "    if not sr.is_file():\n"
    "      visiting.remove(mod)\n"
    "      memo[mod] = (False, active_mt or 0.0)\n"
    "      return memo[mod]\n"
    "    try:\n"
    "      sr_mt = sr.stat().st_mtime\n"
    "      sr_txt = sr.read_text('utf-8', 'replace')\n"
    "    except OSError:\n"
    "      visiting.remove(mod)\n"
    "      memo[mod] = (False, active_mt or 0.0)\n"
    "      return memo[mod]\n"
    "    dep_stale, max_dep = False, 0.0\n"
    "    for dep in imp_re.findall(sr_txt):\n"
    "      dc, dm = visit(dep)\n"
    "      if dc: dep_stale = True\n"
    "      if dm > max_dep: max_dep = dm\n"
    "    visiting.remove(mod)\n"
    "    req_mt = max(sr_mt, max_dep)\n"
    "    if ov_mt is not None and (dep_stale or ov_mt < req_mt):\n"
    "      if pb_mt is not None and not dep_stale and pb_mt >= req_mt:\n"
    "        try: ol_ov.unlink()\n"
    "        except OSError: pass\n"
    "        ov_mt = None\n"
    "        active_mt = pb_mt\n"
    "    if active_mt is not None and not dep_stale and active_mt >= req_mt:\n"
    "      memo[mod] = (False, active_mt)\n"
    "      return memo[mod]\n"
    "    order.append((sr, ol_ov))\n"
    "    memo[mod] = (True, max(req_mt, time.time()))\n"
    "    return memo[mod]\n"
    "  for m in imp_re.findall(pathlib.Path(proof).read_text('utf-8', 'replace')):\n"
    "    visit(m)\n"
    "  deadline = time.monotonic() + helper_to\n"
    "  for sr, ol in order:\n"
    "    rem = deadline - time.monotonic()\n"
    "    if rem <= 0:\n"
    "      sys.stderr.write(f'remote helper olean timeout: {sr.name}\\n')\n"
    "      sys.exit(124)\n"
    "    ol.parent.mkdir(parents=True, exist_ok=True)\n"
    "    tmp_ol = ol.with_name(f'.{ol.stem}.{run_tag}.tmp.olean')\n"
    "    try:\n"
    "      rc = run_killed([lean_bin, '-j', '1', '-M', mem_mb, '-R', str(lean_dir), '-o', str(tmp_ol), str(sr)], rem)\n"
    "      if rc != 0:\n"
    "        if rc == 124: sys.stderr.write(f'remote helper olean timeout: {sr.name}\\n')\n"
    "        sys.exit(rc)\n"
    "      os.replace(tmp_ol, ol)\n"
    "    finally:\n"
    "      try:\n"
    "        if tmp_ol.exists(): tmp_ol.unlink()\n"
    "      except OSError: pass\n"
    "finally:\n"
    "  try: fcntl.flock(lfh.fileno(), fcntl.LOCK_UN)\n"
    "  except OSError: pass\n"
    "  lfh.close()\n"
    "rc = run_killed([lean_bin, '-j', '1', '-M', mem_mb, proof], lean_to)\n"
    "if rc == 124: sys.stderr.write(f'remote lean timeout after {int(lean_to)}s\\n')\n"
    "sys.exit(rc)\n"
)


def check_remote_lean(
    node: FleetNode,
    remote_repo: str,
    lean_file: Path,
    *,
    mem_mb: int = 8000,
    timeout_s: int = 300,
) -> CommandResult:
    """Stream lean_file to remote FleetNode and run isolated overlay build + direct `lean -j 1 -M <mem_mb>`."""
    t0 = time.monotonic()
    if node.is_local:
        return CommandResult(1, "", "check_remote_lean requires a non-local FleetNode", 0.0)
    if not lean_file.is_file():
        return CommandResult(1, "", f"missing file: {lean_file}", 0.0)
    env_pair = resolve_remote_lean_env(node, remote_repo, timeout_s=25)
    if env_pair is None:
        return CommandResult(1, "", f"remote lean env failed for {node.target}:{remote_repo}", time.monotonic() - t0)
    lean_bin, lp = env_pair
    clean_repo = remote_repo.rstrip("/")
    remote_lean_dir = "~/lean" if clean_repo == "~" else f"{clean_repo}/lean"
    stem = re.sub(r"[^A-Za-z0-9_.-]", "_", lean_file.stem)[:40] or "proof"
    run_tag = f"zama_chk_{stem}_{os.getpid()}_{secrets.token_hex(6)}"
    helper_to = min(180, max(10, int(timeout_s)))
    lean_to = max(1, int(timeout_s))
    check_b64 = base64.b64encode(_REMOTE_CHECK_LEAN_PY.encode("utf-8")).decode("ascii")
    remote_cmd = (
        'd=$(mktemp -d /tmp/zama_chk_XXXXXX) || exit 1; '
        f'f="$d/{run_tag}.lean"; '
        'cat > "$f"; '
        f'LEAN_PATH={shlex.quote(lp)} python3 -c "import base64; exec(base64.b64decode(\'{check_b64}\'))" '
        f'"$f" {shlex.quote(remote_lean_dir)} {shlex.quote(lean_bin)} {int(mem_mb)} {helper_to} {lean_to} {shlex.quote(run_tag)}; '
        'rc=$?; rm -rf "$d"; exit $rc'
    )
    try:
        src = lean_file.read_text(encoding="utf-8")
        proc = subprocess.run(
            [*node.ssh_args(), remote_cmd],
            input=src,
            capture_output=True,
            text=True,
            timeout=lean_to + helper_to + 15,
        )
        if proc.returncode == 124 and "timeout" not in (proc.stderr or "").lower():
            return CommandResult(124, proc.stdout, f"remote lean timeout after {lean_to}s ({node.name})", time.monotonic() - t0)
        return CommandResult(proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0)
    except subprocess.TimeoutExpired:
        try:
            subprocess.run(
                [*node.ssh_args(), f"pkill -KILL -f {shlex.quote(run_tag)} >/dev/null 2>&1 || true"],
                capture_output=True,
                text=True,
                timeout=6,
            )
        except Exception:
            pass
        return CommandResult(124, "", f"remote lean timeout after {timeout_s}s ({node.name})", time.monotonic() - t0)
    except Exception as exc:
        return CommandResult(1, "", f"remote lean error ({node.name}): {exc}", time.monotonic() - t0)


_REMOTE_EXEC_PY = (
    "import base64, os, signal, subprocess, sys\n"
    "cmd_b64, to_s, run_tag = sys.argv[1:4]\n"
    "cmd = base64.b64decode(cmd_b64).decode('utf-8')\n"
    "env = dict(os.environ)\n"
    "home = env.get('HOME') or os.path.expanduser('~')\n"
    "extra = f'{home}/bin:{home}/.local/bin:{home}/.elan/bin:/opt/homebrew/bin:/usr/local/bin'\n"
    "env['PATH'] = extra + (':' + env['PATH'] if env.get('PATH') else '')\n"
    "env['ZAMA_RUN_TAG'] = run_tag\n"
    "p = subprocess.Popen(['sh', '-c', cmd], env=env, start_new_session=True)\n"
    "try:\n"
    "  sys.exit(p.wait(timeout=max(1.0, float(to_s))))\n"
    "except subprocess.TimeoutExpired:\n"
    "  try: os.killpg(p.pid, signal.SIGKILL)\n"
    "  except OSError: pass\n"
    "  try: p.wait(timeout=5)\n"
    "  except Exception: pass\n"
    "  sys.stderr.write(f'remote exec timeout after {to_s}s\\n')\n"
    "  sys.exit(124)\n"
)


def run_remote_cmd(
    node: FleetNode,
    command: str,
    *,
    timeout_s: int = 300,
    stdin_text: str | None = None,
) -> CommandResult:
    """Execute a shell command on a remote FleetNode with user PATH and clean process-group timeout."""
    t0 = time.monotonic()
    if node.is_local:
        return CommandResult(1, "", "run_remote_cmd requires a non-local FleetNode", 0.0)
    run_tag = f"zama_exec_{os.getpid()}_{secrets.token_hex(6)}"
    exec_b64 = base64.b64encode(_REMOTE_EXEC_PY.encode("utf-8")).decode("ascii")
    cmd_b64 = base64.b64encode(command.encode("utf-8")).decode("ascii")
    remote_to = max(1, int(timeout_s))
    remote_cmd = (
        f'python3 -c "import base64; exec(base64.b64decode(\'{exec_b64}\'))" '
        f'{shlex.quote(cmd_b64)} {remote_to} {shlex.quote(run_tag)}'
    )
    try:
        proc = subprocess.run(
            [*node.ssh_args(), remote_cmd],
            input=stdin_text,
            capture_output=True,
            text=True,
            timeout=remote_to + 15,
        )
        if proc.returncode == 124 and "timeout" not in (proc.stderr or "").lower():
            return CommandResult(124, proc.stdout, f"remote exec timeout after {remote_to}s ({node.name})", time.monotonic() - t0)
        return CommandResult(proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0)
    except subprocess.TimeoutExpired:
        try:
            subprocess.run(
                [*node.ssh_args(), f"pkill -KILL -f {shlex.quote(run_tag)} >/dev/null 2>&1 || true"],
                capture_output=True,
                text=True,
                timeout=6,
            )
        except Exception:
            pass
        return CommandResult(124, "", f"remote exec timeout after {timeout_s}s ({node.name})", time.monotonic() - t0)
    except Exception as exc:
        return CommandResult(1, "", f"remote exec error ({node.name}): {exc}", time.monotonic() - t0)


_REMOTE_SOLVE_PY = (
    "import base64,json,os,re,subprocess,sys,tempfile\n"
    "d=json.load(sys.stdin)\n"
    "sdir=os.path.expanduser('~/Zama/solvers/'+d['solver'])\n"
    "to=int(d.get('timeout') or 60)\n"
    "with tempfile.TemporaryDirectory(prefix='zama_r_') as td:\n"
    " rj=os.path.join(td,d['row_name'])\n"
    " open(rj,'wb').write(base64.b64decode(d['row_b64']))\n"
    " try:\n"
    "  p=subprocess.run([sys.executable,'solve.py',rj,td],cwd=sdir,capture_output=True,text=True,timeout=to)\n"
    " except subprocess.TimeoutExpired:\n"
    "  print(json.dumps({'ok':False,'rc':124,'stdout':'','stderr':f'remote solver timeout after {to}s'})); sys.exit(0)\n"
    " m=re.search(r'^OK\\s+(\\S+)',p.stdout,re.M) if p.returncode==0 else None\n"
    " lp=m.group(1) if m else ''\n"
    " if lp and not os.path.isabs(lp): lp=os.path.join(sdir,lp)\n"
    " if m and os.path.isfile(lp):\n"
    "  print(json.dumps({'ok':True,'name':os.path.basename(lp),'b64':base64.b64encode(open(lp,'rb').read()).decode(),'stdout':p.stdout,'stderr':p.stderr}))\n"
    " else:\n"
    "  print(json.dumps({'ok':False,'rc':p.returncode,'stdout':p.stdout[-400:],'stderr':p.stderr[-400:]}))\n"
)


_REMOTE_SOLVE_B64 = base64.b64encode(_REMOTE_SOLVE_PY.encode("utf-8")).decode("ascii")
_REMOTE_SOLVE_CMD = f"python3 -c 'import base64; exec(base64.b64decode(\"{_REMOTE_SOLVE_B64}\"))'"


def run_remote_solver(
    node: FleetNode,
    solver_name: str,
    row_path: Path,
    out_dir: Path,
    timeout_s: int,
) -> SolveResult | None:
    """Offload a solver invocation to a remote SSH FleetNode in 1 multiplexed SSH round-trip."""
    if node.is_local:
        return None
    t0 = time.monotonic()
    try:
        payload = json.dumps({
            "solver": solver_name,
            "row_name": row_path.name,
            "row_b64": base64.b64encode(row_path.read_bytes()).decode("ascii"),
            "timeout": timeout_s,
        })
        proc = subprocess.run(
            [*node.ssh_args(), _REMOTE_SOLVE_CMD],
            input=payload,
            capture_output=True,
            text=True,
            timeout=timeout_s + 20,
        )
        elapsed = time.monotonic() - t0
        if proc.returncode != 0 or not proc.stdout.strip():
            return None
        res = json.loads(proc.stdout.strip().splitlines()[-1])
        if not res.get("ok") or not res.get("b64"):
            return SolveResult(False, solver_name, None, elapsed, str(res.get("stdout") or ""), str(res.get("stderr") or ""))
        out_dir.mkdir(parents=True, exist_ok=True)
        local_dst = out_dir / str(res["name"])
        local_dst.write_bytes(base64.b64decode(res["b64"]))
        return SolveResult(True, solver_name, local_dst, elapsed, str(res.get("stdout") or ""), str(res.get("stderr") or ""))
    except subprocess.TimeoutExpired:
        return SolveResult(False, solver_name, None, time.monotonic() - t0, "", f"remote solver timeout after {timeout_s}s")
    except Exception:
        return None


_REMOTE_SUBMIT_PY = """import base64, json, os, subprocess, sys, time, urllib.request
from pathlib import Path

d = json.load(sys.stdin)
repo = Path(os.path.expanduser(d['repo']))
uid = d['unit_id']
lean_name = d['lean_name']
lean_bytes = base64.b64decode(d['lean_b64'])
row = d.get('row') or {'id': uid}
value_k = d.get('value_k')
reserved = bool(d.get('reserved'))
handle = d.get('handle') or ''
model = d.get('model') or 'deterministic'
t0 = time.monotonic()

env = os.environ.copy()
home = os.path.expanduser('~')
env['PATH'] = f"{home}/.local/bin:{home}/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:" + env.get('PATH', '')
if handle:
    env['PNP_HANDLE'] = handle
env['PNP_MODEL'] = model

def run(cmd, to=360):
    try:
        p = subprocess.run(cmd, cwd=str(repo), env=env, capture_output=True, text=True, timeout=to)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, '', f'timeout after {to}s: {" ".join(cmd[:3])}'

def clean():
    lockf = repo / '.git' / 'index.lock'
    if lockf.is_file() and (time.time() - lockf.stat().st_mtime) > 120.0:
        lockf.unlink(missing_ok=True)
    run(['git', 'checkout', '-f', 'main'], 20)
    run(['git', 'reset', '--hard', 'HEAD'], 20)
    rc, st, _ = run(['git', 'status', '--porcelain'], 15)
    for line in st.splitlines():
        if line.startswith('?? '):
            rel = line[3:].strip()
            if rel and not rel.startswith('.pnp/'):
                p = repo / rel
                if p.is_file():
                    p.unlink(missing_ok=True)
    stamp = Path(f'/tmp/zama_air_pull_{repo.name}.ts')
    now_t = time.time()
    try:
        last_t = float(stamp.read_text()) if stamp.is_file() else 0.0
    except Exception:
        last_t = 0.0
    if now_t - last_t >= 600.0:
        stamp.write_text(str(now_t))
        rc_f, _, _ = run(['git', 'fetch', '--quiet', 'upstream', 'main'], 25)
        if rc_f == 0:
            run(['git', 'reset', '--hard', 'upstream/main'], 15)

def receipt_path():
    for c in (repo / '.pnp' / 'held' / f'{uid}.json', repo / '.pnp' / f'{uid}.json'):
        if c.is_file():
            return c
    return None

def ensure_receipt():
    if receipt_path() is not None:
        return
    gap = dict(row) if isinstance(row, dict) else {'id': uid}
    if not gap.get('imports') or not gap.get('file'):
        try:
            req = urllib.request.Request(f'https://pequalnp.com/desk/row?gap={uid}', headers={'User-Agent': 'Zama/1.2'})
            with urllib.request.urlopen(req, timeout=10) as resp:
                data = json.loads(resp.read().decode('utf-8'))
            if isinstance(data, dict):
                gaps = data.get('gaps')
                if isinstance(gaps, list) and gaps and isinstance(gaps[0], dict):
                    merged = dict(gaps[0])
                    merged.update({k: v for k, v in gap.items() if k not in merged or not merged.get(k)})
                    gap = merged
        except Exception:
            pass
    if not gap.get('file'):
        gap['file'] = f'lean/PEqualNP/Outside/{lean_name}'
    if not gap.get('module'):
        gap['module'] = f'PEqualNP.Outside.{Path(lean_name).stem}'
    rp = repo / '.pnp' / f'{uid}.json'
    rp.parent.mkdir(parents=True, exist_ok=True)
    rp.write_text(json.dumps({'gap': gap}, indent=1), encoding='utf-8')

def gap_file():
    rp = receipt_path()
    if rp is None:
        return None
    try:
        g = json.loads(rp.read_text(encoding='utf-8')).get('gap') or {}
        return g.get('file')
    except Exception:
        return None

clean()
try:
    unleased = reserved or (isinstance(row, dict) and row.get('offerable') is False)
    if not unleased and receipt_path() is None:
        rc_n, out_n, err_n = run(['bash', 'tools/pnp.sh', 'next', '--another', '--proof-of', uid], 15)
        low = (out_n + '\\n' + err_n).lower()
        if 'waits for review' in low or 'already proved' in low:
            print(json.dumps({'rc': 1, 'stdout': out_n[-400:], 'stderr': (out_n or err_n)[-400:], 'elapsed_s': time.monotonic() - t0}))
            sys.exit(0)
        if rc_n != 0 or receipt_path() is None:
            unleased = True
    if unleased:
        ensure_receipt()
    if value_k is not None:
        run(['bash', 'tools/pnp.sh', 'value', uid, str(value_k)], 30)
    gf = gap_file()
    if gf:
        rc_t, _, _ = run(['git', 'ls-files', '--error-unmatch', gf], 10)
        if rc_t == 0:
            print(json.dumps({'rc': 1, 'stdout': '', 'stderr': f'already proved: {gf} already exists on main', 'elapsed_s': time.monotonic() - t0}))
            sys.exit(0)
        dst = repo / gf
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(lean_bytes)
        rc_c, out_c, err_c = run(['bash', 'tools/pnp.sh', 'check', uid], 360)
        if rc_c != 0:
            print(json.dumps({'rc': rc_c, 'stdout': out_c[-500:], 'stderr': err_c[-500:], 'elapsed_s': time.monotonic() - t0}))
            sys.exit(0)
    cmd = ['bash', 'tools/pnp.sh', 'submit', uid] + (['--unleased'] if unleased else [])
    rc_s, out_s, err_s = run(cmd, 240)
    if rc_s != 0 and not unleased:
        low_s = (out_s + '\\n' + err_s).lower()
        if 'lease' in low_s or 'held by' in low_s or '--unleased' in low_s:
            ensure_receipt()
            rc_s, out_s, err_s = run(['bash', 'tools/pnp.sh', 'submit', uid, '--unleased'], 240)
    print(json.dumps({'rc': rc_s, 'stdout': out_s[-500:], 'stderr': err_s[-500:], 'elapsed_s': time.monotonic() - t0}))
finally:
    clean()
"""
_REMOTE_SUBMIT_B64 = base64.b64encode(_REMOTE_SUBMIT_PY.encode("utf-8")).decode("ascii")
_REMOTE_SUBMIT_CMD = f"python3 -c 'import base64; exec(base64.b64decode(\"{_REMOTE_SUBMIT_B64}\"))'"


class RemoteSubmitBridge:
    """Offloads Lean check + PR submit to a remote clone on a FleetNode (e.g. Mac Air pnp-cal2..6)."""

    def __init__(self, node: FleetNode, remote_repo: str, *, handle: str = "", model: str = "deterministic") -> None:
        self.node = node
        self.remote_repo = remote_repo
        self.handle = handle
        self.model = model
        self.label = f"{node.name}:{Path(remote_repo).name}"

    def submit_ahead(
        self,
        unit_id: str,
        lean_file: Path,
        timeout_s: int = 360,
        *,
        value_k: int | str | None = None,
        reserved: bool = False,
        row: dict | None = None,
    ) -> CommandResult:
        t0 = time.monotonic()
        try:
            payload = json.dumps({
                "repo": self.remote_repo,
                "unit_id": unit_id,
                "lean_name": lean_file.name,
                "lean_b64": base64.b64encode(lean_file.read_bytes()).decode("ascii"),
                "row": row or {"id": unit_id},
                "value_k": value_k,
                "reserved": reserved,
                "handle": self.handle,
                "model": self.model,
            })
            proc = subprocess.run(
                [*self.node.ssh_args(), _REMOTE_SUBMIT_CMD],
                input=payload,
                capture_output=True,
                text=True,
                timeout=max(timeout_s, 420),
            )
            elapsed = time.monotonic() - t0
            if proc.returncode != 0 or not proc.stdout.strip():
                return CommandResult(proc.returncode or 1, proc.stdout[-400:], (proc.stderr or "remote submit ssh error")[-400:], elapsed)
            res = json.loads(proc.stdout.strip().splitlines()[-1])
            return CommandResult(int(res.get("rc", 1)), str(res.get("stdout") or ""), str(res.get("stderr") or ""), float(res.get("elapsed_s", elapsed)))
        except subprocess.TimeoutExpired:
            return CommandResult(124, "", f"remote submit timeout after {timeout_s}s ({self.label})", time.monotonic() - t0)
        except Exception as exc:
            return CommandResult(1, "", f"remote submit error ({self.label}): {exc}", time.monotonic() - t0)

    def submit(self, unit_id: str, lean_file: Path, timeout_s: int = 360, **kwargs) -> CommandResult:
        return self.submit_ahead(unit_id, lean_file, timeout_s=timeout_s)
