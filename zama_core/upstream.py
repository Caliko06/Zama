"""Upstream pequalnp.com integration (tools/pnp.sh + CONTRIBUTING.md pre-lint)."""
from __future__ import annotations

import json
import os
import re
import subprocess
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
    for lineno, line in enumerate(lines, 1):
        stripped = line.strip()
        if in_imports:
            if stripped.startswith("import "):
                if any(tok in stripped for tok in ("public ", "meta ", "module ")):
                    errors.append(f"L{lineno}: disallowed import modifier")
                continue
            elif stripped == "":
                in_imports = False
            else:
                in_imports = False

        if not in_imports and re.search(r"\bimport\b", line):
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

    def __init__(self, pnp_repo: Path, handle: str = "", model: str = "deterministic") -> None:
        self.pnp_repo = pnp_repo
        self.pnp_sh = pnp_repo / "tools" / "pnp.sh"
        self.handle = handle
        self.model = model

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

    def next_unit(
        self,
        unit_id: str | None = None,
        hard: bool = False,
        proof_of: str | None = None,
    ) -> tuple[dict[str, Any] | None, CommandResult]:
        args = ["next"]
        if proof_of:
            args += ["--proof-of", proof_of]
        elif unit_id:
            args += ["--unit", unit_id]
        elif hard:
            args += ["--hard"]
        res = self._run(args, timeout_s=60)
        if res.rc != 0:
            return None, res
        # Parse unit id from pnp.sh output and load the held receipt JSON
        m = re.search(r"\b(L-[a-zA-Z0-9_-]+)\b", res.stdout)
        if not m:
            return None, res
        uid = m.group(1)
        held_dir = self.pnp_repo / ".pnp" / "held"
        for cand in (held_dir / f"{uid}.json", held_dir / f"{uid}.sent.json"):
            if cand.is_file():
                return json.loads(cand.read_text(encoding="utf-8")), res
        return {"id": uid, "raw_output": res.stdout}, res

    def check(self, unit_id: str, lean_file: Path, timeout_s: int = 180) -> CommandResult:
        return self._run(["check", unit_id, str(lean_file.resolve())], timeout_s=timeout_s)

    def check_standalone_lean(self, lean_file: Path, timeout_s: int = 180) -> CommandResult:
        """Verify a standalone .lean file directly using upstream Lean toolchain (no desk lease needed)."""
        t0 = time.monotonic()
        lean_dir = self.pnp_repo / "lean"
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(lean_file.resolve())],
                cwd=str(lean_dir),
                env=self._env(),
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
        timeout_s: int = 120,
        retries: int = 1,
        unleased: bool = False,
    ) -> CommandResult:
        cmd = ["submit"]
        if unleased:
            cmd.append("--unleased")
        cmd += [unit_id, str(lean_file.resolve())]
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
        held_dir = self.pnp_repo / ".pnp" / "held"
        return (held_dir / f"{unit_id}.json").is_file() or (held_dir / f"{unit_id}.sent.json").is_file()

    def set_value(self, unit_id: str, value_k: int | str, timeout_s: int = 30) -> CommandResult:
        """Register the exact computed VALUE for a value-kind unit via tools/pnp.sh value."""
        return self._run(["value", unit_id, str(value_k)], timeout_s=timeout_s)

    def submit_ahead(
        self,
        unit_id: str,
        lean_file: Path,
        timeout_s: int = 120,
        *,
        value_k: int | str | None = None,
        reserved: bool = False,
    ) -> CommandResult:
        """Solve-ahead submit: register value if needed, reuse lease or next --proof-of, fallback --unleased."""
        if value_k is not None:
            self.set_value(unit_id, value_k)
        if reserved:
            return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=True)
        if self.has_local_lease(unit_id):
            res = self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=False)
            if res.rc == 0:
                return res
            return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=True)
        _row, lease_res = self.next_unit(proof_of=unit_id)
        if lease_res.rc == 0:
            if value_k is not None:
                self.set_value(unit_id, value_k)
            return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=False)
        return self.submit(unit_id, lean_file, timeout_s=timeout_s, unleased=True)

    def release(self, unit_id: str, reason: str = "no_solver") -> CommandResult:
        return self._run(["release", unit_id, reason], timeout_s=60)
