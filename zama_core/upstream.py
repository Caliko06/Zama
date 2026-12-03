"""Upstream pequalnp.com integration (tools/pnp.sh + CONTRIBUTING.md pre-lint)."""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

MAX_PROOF_BYTES = 524_288  # 512 KiB hard limit in pequalnp CONTRIBUTING.md
ALLOWED_LIMIT_OPTIONS = frozenset({
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxHeartbeats",
    "synthInstance.maxSize",
})


@dataclass
class LintResult:
    ok: bool
    errors: list[str]
    size_bytes: int


def _norm_ws(text: str) -> str:
    return " ".join(text.split())


def prelint_lean(
    path: Path,
    *,
    template: str | None = None,
    value_k: int | str | None = None,
) -> LintResult:
    """Fast local check enforcing pequalnp CONTRIBUTING.md, tools/pnp.sh & Shipping acceptance rules."""
    errors: list[str] = []
    if not path.is_file():
        return LintResult(False, [f"missing file: {path}"], 0)

    raw = path.read_bytes()
    size = len(raw)
    if size >= MAX_PROOF_BYTES:
        errors.append(f"file size {size} >= {MAX_PROOF_BYTES} bytes (512 KiB limit)")

    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as e:
        return LintResult(False, [f"not valid UTF-8: {e}"], size)

    lines = text.splitlines()
    in_imports = True
    seen_import = False
    for lineno, line in enumerate(lines, 1):
        stripped = line.strip()
        if in_imports:
            if stripped.startswith("import "):
                seen_import = True
                if any(tok in stripped for tok in ("public ", "meta ", "module ")):
                    errors.append(f"L{lineno}: disallowed import modifier")
                continue
            elif stripped == "" or stripped.startswith("--"):
                if seen_import and stripped == "":
                    in_imports = False
                continue
            else:
                in_imports = False

        code_part = line.split("--", 1)[0]
        if not in_imports and re.search(r"\bimport\b", code_part):
            errors.append(f"L{lineno}: word 'import' forbidden after import block")

        if re.search(r"\bsorry\b", line):
            errors.append(f"L{lineno}: 'sorry' is forbidden")

        if re.search(r"\bnative_decide\b", line):
            errors.append(f"L{lineno}: 'native_decide' is forbidden")

        if re.match(r"^\s*axiom\b", line):
            errors.append(f"L{lineno}: 'axiom' is forbidden")

        if re.match(r"^\s*set_option\b", line):
            m = re.match(r"^\s*set_option\s+([A-Za-z0-9_.]+)\s+\S+\s+in\s*$", line)
            if not m:
                errors.append(f"L{lineno}: set_option must use 'set_option <opt> <val> in'")
            elif m.group(1) not in ALLOWED_LIMIT_OPTIONS:
                errors.append(f"L{lineno}: disallowed option '{m.group(1)}' (only 4 limit options allowed)")

    # Shipping acceptance gate: verify theorem statement matches upstream row template
    if template:
        expected = template.replace("@@VALUE@@", str(value_k)) if value_k is not None else template
        # Strip trailing `:= by sorry` / `:= by` from template so we match the theorem signature
        sig = re.split(r":=\s*by\b", expected, maxsplit=1)[0].strip()
        if sig and "@@VALUE@@" not in sig:
            if _norm_ws(sig) not in _norm_ws(text):
                errors.append("theorem statement does not match upstream row template")

    return LintResult(len(errors) == 0, errors, size)


@dataclass
class CommandResult:
    rc: int
    stdout: str
    stderr: str
    elapsed_s: float


class UpstreamBridge:
    """Thin wrapper around <PNP_REPO>/tools/pnp.sh."""

    def __init__(
        self,
        pnp_repo: Path,
        handle: str = "",
        model: str = "deterministic",
        lean_sem: threading.Semaphore | None = None,
    ) -> None:
        self.pnp_repo = pnp_repo
        self.pnp_sh = pnp_repo / "tools" / "pnp.sh"
        self.handle = handle
        self.model = model
        self._git_lock = threading.Lock()
        self._lean_sem = lean_sem
        self._last_pull_ts = 0.0

    def is_ready(self) -> tuple[bool, str]:
        if not self.pnp_repo.is_dir():
            return False, f"PNP_REPO not found: {self.pnp_repo}"
        if not self.pnp_sh.is_file():
            return False, f"tools/pnp.sh not found in {self.pnp_repo}"
        return True, str(self.pnp_sh)

    def _env(self) -> dict[str, str]:
        env = os.environ.copy()
        if self.handle:
            env["PNP_HANDLE"] = self.handle
        if self.model:
            env["PNP_MODEL"] = self.model
        return env

    def _run(self, args: list[str], timeout_s: int = 300) -> CommandResult:
        t0 = time.monotonic()
        try:
            proc = subprocess.run(
                [str(self.pnp_sh), *args],
                cwd=str(self.pnp_repo),
                env=self._env(),
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            return CommandResult(proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0)
        except subprocess.TimeoutExpired as e:
            return CommandResult(
                124,
                (e.stdout or "") if isinstance(e.stdout, str) else "",
                f"timeout after {timeout_s}s",
                time.monotonic() - t0,
            )

    def _run_desk(self, args: list[str], timeout_s: int = 60) -> CommandResult:
        res = self._run(args, timeout_s=timeout_s)
        if res.rc != 0:
            blob = res.stdout + "\n" + res.stderr
            if "429" in blob or "retry_after_s" in blob:
                m = re.search(r'"retry_after_s"\s*:\s*(\d+)', blob)
                wait_s = min(int(m.group(1)) + 1, 30) if m else 10
                time.sleep(wait_s)
                res = self._run(args, timeout_s=timeout_s)
        return res

    def _receipt_path(self, unit_id: str) -> Path | None:
        for cand in (
            self.pnp_repo / ".pnp" / f"{unit_id}.json",
            self.pnp_repo / ".pnp" / "held" / f"{unit_id}.json",
            self.pnp_repo / ".pnp" / "held" / f"{unit_id}.sent.json",
        ):
            if cand.is_file():
                return cand
        return None

    def _gap_file(self, unit_id: str) -> str | None:
        rp = self._receipt_path(unit_id)
        if not rp:
            return None
        try:
            data = json.loads(rp.read_text(encoding="utf-8"))
        except Exception:
            return None
        gap = data.get("gap") if isinstance(data, dict) else None
        if isinstance(gap, dict) and gap.get("file"):
            return str(gap["file"])
        return None

    def _git(self, args: list[str], timeout_s: int = 30) -> CommandResult:
        t0 = time.monotonic()
        try:
            proc = subprocess.run(
                ["git", *args],
                cwd=str(self.pnp_repo),
                env=self._env(),
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            return CommandResult(proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0)
        except subprocess.TimeoutExpired:
            return CommandResult(124, "", f"git timeout after {timeout_s}s", time.monotonic() - t0)

    def _clean_to_main(self) -> None:
        # Guard: only touch git inside a real pequalnp-proofs checkout (never Zama itself or mock test dirs)
        if not ((self.pnp_repo / ".git").exists() and (self.pnp_repo / "lean" / "PEqualNP").is_dir()):
            return
        self._git(["checkout", "-f", "main"])
        st = self._git(["status", "--porcelain"])
        for line in st.stdout.splitlines():
            if line.startswith("?? "):
                rel = line[3:].strip()
                if rel and not rel.startswith(".pnp/"):
                    p = self.pnp_repo / rel
                    if p.is_file():
                        p.unlink(missing_ok=True)
        now = time.monotonic()
        if now - self._last_pull_ts >= 300.0:
            self._last_pull_ts = now
            for remote in ("upstream", "origin"):
                fr = self._git(["fetch", "--quiet", remote, "main"], timeout_s=20)
                if fr.rc == 0:
                    self._git(["reset", "--hard", f"{remote}/main"], timeout_s=15)
                    break

    def next_unit(
        self,
        unit_id: str | None = None,
        hard: bool = False,
        proof_of: str | None = None,
        timeout_s: int = 15,
    ) -> tuple[dict[str, Any] | None, CommandResult]:
        args = ["next"]
        if proof_of:
            args += ["--another", "--proof-of", proof_of]
        elif unit_id:
            args += ["--unit", unit_id]
        elif hard:
            args += ["--hard"]
        res = self._run_desk(args, timeout_s=timeout_s)
        if res.rc != 0:
            return None, res
        m = re.search(r"\b(L-[a-zA-Z0-9_-]+)\b", res.stdout)
        if not m:
            return None, res
        uid = m.group(1)
        rp = self._receipt_path(uid)
        if rp is not None:
            return json.loads(rp.read_text(encoding="utf-8")), res
        return {"id": uid, "raw_output": res.stdout}, res

    def check(self, unit_id: str, lean_file: Path, timeout_s: int = 360) -> CommandResult:
        gap_file = self._gap_file(unit_id)
        if gap_file and lean_file.is_file():
            if (self.pnp_repo / ".git").exists() and (self.pnp_repo / "lean" / "PEqualNP").is_dir():
                tracked = self._git(["ls-files", "--error-unmatch", gap_file], timeout_s=10)
                if tracked.rc == 0:
                    return CommandResult(1, "", f"already proved: {gap_file} already exists on main", 0.0)
            dst = self.pnp_repo / gap_file
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(lean_file, dst)
        return self._run(["check", unit_id], timeout_s=timeout_s)

    def _resolve_lean_env(self, lean_dir: Path) -> tuple[str, dict[str, str]] | None:
        """Resolve direct `lean` binary + cached LEAN_PATH once per lean_dir (skips 689 MB `lake` overhead)."""
        cache = getattr(self, "_lean_env_cache", None)
        if cache is None:
            cache = {}
            self._lean_env_cache = cache
        key = str(lean_dir.resolve())
        if key in cache:
            return cache[key]
        base_env = self._env()
        try:
            proc = subprocess.run(
                ["lake", "env", "sh", "-c", 'printf "%s\\n%s\\n" "$(command -v lean)" "$LEAN_PATH"'],
                cwd=key,
                env=base_env,
                capture_output=True,
                text=True,
                timeout=30,
            )
            lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            if proc.returncode == 0 and len(lines) >= 2 and os.path.isfile(lines[0]):
                env = dict(base_env)
                env["LEAN_PATH"] = lines[1]
                cache[key] = (lines[0], env)
                return cache[key]
        except Exception:
            pass
        cache[key] = None
        return None

    def check_standalone_lean(self, lean_file: Path, timeout_s: int = 360) -> CommandResult:
        """Verify a standalone .lean file directly using cached LEAN_PATH + `lean -j 1 -M 4500` (fallback: `lake env lean`)."""
        t0 = time.monotonic()
        lean_dir = self.pnp_repo / "lean"
        mem_mb = os.environ.get("ZAMA_LEAN_MEM_MB", "4500")
        resolved = self._resolve_lean_env(lean_dir)
        if resolved is not None:
            lean_bin, env = resolved
            cmd = [lean_bin, "-j", "1", "-M", str(mem_mb), str(lean_file.resolve())]
        else:
            env = self._env()
            cmd = ["lake", "env", "lean", str(lean_file.resolve())]
        try:
            proc = subprocess.run(
                cmd,
                cwd=str(lean_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            return CommandResult(proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0)
        except subprocess.TimeoutExpired:
            return CommandResult(124, "", f"lean timeout after {timeout_s}s", time.monotonic() - t0)

    def submit(
        self,
        unit_id: str,
        lean_file: Path,
        timeout_s: int = 240,
        retries: int = 1,
        unleased: bool = False,
    ) -> CommandResult:
        gap_file = self._gap_file(unit_id)
        if gap_file and lean_file.is_file():
            if (self.pnp_repo / ".git").exists() and (self.pnp_repo / "lean" / "PEqualNP").is_dir():
                tracked = self._git(["ls-files", "--error-unmatch", gap_file], timeout_s=10)
                if tracked.rc == 0:
                    return CommandResult(1, "", f"already proved: {gap_file} already exists on main", 0.0)
            dst = self.pnp_repo / gap_file
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(lean_file, dst)
            if self._lean_sem is not None:
                with self._lean_sem:
                    chk = self._run(["check", unit_id], timeout_s=max(360, timeout_s))
            else:
                chk = self._run(["check", unit_id], timeout_s=max(360, timeout_s))
            if chk.rc != 0:
                return chk
        cmd = ["submit", unit_id]
        if unleased:
            cmd.append("--unleased")
        res = self._run(cmd, timeout_s=timeout_s)
        for _ in range(max(0, retries)):
            if res.rc == 0:
                return res
            err_blob = (res.stderr + "\n" + res.stdout).lower()
            if "remote unpack failed" in err_blob or "index-pack failed" in err_blob:
                time.sleep(1.5)
                res = self._run(cmd, timeout_s=timeout_s)
            else:
                break
        return res

    def has_local_lease(self, unit_id: str) -> bool:
        """Return True if tools/pnp.sh already holds a local lease receipt for unit_id."""
        return self._receipt_path(unit_id) is not None

    def set_value(self, unit_id: str, value_k: int | str, timeout_s: int = 30) -> CommandResult:
        """Register the exact computed VALUE for a value-kind unit via tools/pnp.sh value."""
        return self._run_desk(["value", unit_id, str(value_k)], timeout_s=timeout_s)

    def _ensure_unleased_receipt(self, unit_id: str, lean_file: Path, row: dict[str, Any] | None) -> None:
        if self._receipt_path(unit_id) is not None:
            return
        if not (self.pnp_repo / "lean" / "PEqualNP").is_dir():
            return
        gap = dict(row) if isinstance(row, dict) else {"id": unit_id}
        if not gap.get("imports") or not gap.get("file"):
            try:
                import urllib.request
                url = f"https://pequalnp.com/desk/row?gap={unit_id}"
                req = urllib.request.Request(url, headers={"User-Agent": "zama/1.0"})
                with urllib.request.urlopen(req, timeout=10) as resp:
                    payload = json.loads(resp.read().decode("utf-8"))
                hydrated = payload.get("gap") if isinstance(payload, dict) and isinstance(payload.get("gap"), dict) else payload
                if isinstance(hydrated, dict):
                    gaps = hydrated.get("gaps")
                    if isinstance(gaps, list) and gaps and isinstance(gaps[0], dict):
                        hydrated = gaps[0]
                    merged = dict(hydrated)
                    merged.update({k: v for k, v in gap.items() if k not in merged or not merged.get(k)})
                    gap = merged
            except Exception:
                pass
        if not gap.get("file"):
            gap["file"] = f"lean/PEqualNP/Outside/{lean_file.name}"
        if not gap.get("module"):
            gap["module"] = f"PEqualNP.Outside.{lean_file.stem}"
        rp = self.pnp_repo / ".pnp" / f"{unit_id}.json"
        rp.parent.mkdir(parents=True, exist_ok=True)
        rp.write_text(json.dumps({"gap": gap}, indent=1), encoding="utf-8")

    def submit_ahead(
        self,
        unit_id: str,
        lean_file: Path,
        timeout_s: int = 240,
        *,
        value_k: int | str | None = None,
        reserved: bool = False,
        row: dict[str, Any] | None = None,
    ) -> CommandResult:
        """Solve-ahead submit: clean main, lease/value, copy+check, submit, return to main."""
        with self._git_lock:
            self._clean_to_main()
            try:
                fast_unleased = reserved or (isinstance(row, dict) and row.get("offerable") is False)
                if fast_unleased:
                    self._ensure_unleased_receipt(unit_id, lean_file, row)
                    if value_k is not None:
                        self.set_value(unit_id, value_k)
                    return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=True)
                if not self.has_local_lease(unit_id):
                    # Adopt lease receipt from primary pnp_repo if async lease thread acquired it there
                    primary_pnp = Path(os.environ.get("PNP_REPO", "")).expanduser()
                    if primary_pnp.is_dir() and primary_pnp.resolve() != self.pnp_repo.resolve():
                        for cand in (primary_pnp / ".pnp" / "held" / f"{unit_id}.json", primary_pnp / ".pnp" / f"{unit_id}.json"):
                            if cand.is_file():
                                dst_rp = self.pnp_repo / ".pnp" / f"{unit_id}.json"
                                dst_rp.parent.mkdir(parents=True, exist_ok=True)
                                shutil.copy2(cand, dst_rp)
                                break
                if not self.has_local_lease(unit_id):
                    _row, lease_res = self.next_unit(proof_of=unit_id)
                    out_low = (lease_res.stdout + "\n" + lease_res.stderr).lower()
                    if "waits for review" in out_low or "already proved" in out_low:
                        return CommandResult(1, lease_res.stdout, (lease_res.stdout.strip() or lease_res.stderr.strip()), lease_res.elapsed_s)
                    if lease_res.rc != 0 or not self.has_local_lease(unit_id):
                        self._ensure_unleased_receipt(unit_id, lean_file, row)
                        if value_k is not None:
                            self.set_value(unit_id, value_k)
                        return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=True)
                if value_k is not None:
                    self.set_value(unit_id, value_k)
                res = self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=False)
                if res.rc == 0:
                    return res
                err_blob = (res.stderr + "\n" + res.stdout).lower()
                if "lease" in err_blob or "held by" in err_blob or "--unleased" in err_blob:
                    self._ensure_unleased_receipt(unit_id, lean_file, row)
                    return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=True)
                return res
            finally:
                self._clean_to_main()

    def release(self, unit_id: str, reason: str = "no_solver") -> CommandResult:
        return self._run(["release", unit_id, reason], timeout_s=60)
