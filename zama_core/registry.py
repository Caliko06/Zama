"""Auto-discovered deterministic solver registry (solvers/*/solver.json)."""
from __future__ import annotations

import json
import re
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class SolverSpec:
    name: str
    family: str
    description: str
    match_regex: str
    command: tuple[str, ...]
    build: tuple[str, ...]
    timeout_s: int
    directory: Path

    def matches(self, row: dict[str, Any]) -> bool:
        blob = row_statement_text(row)
        return re.search(self.match_regex, blob, re.DOTALL) is not None


@dataclass
class SolveResult:
    ok: bool
    solver: str
    lean_path: Path | None
    elapsed_s: float
    stdout: str
    stderr: str
    reason: str = ""


def row_statement_text(row: dict[str, Any]) -> str:
    inner = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else row
    parts = [str(inner.get(k) or "") for k in ("template", "statement", "title", "prompt")]
    return "\n".join(p for p in parts if p)


def row_unit_id(row: dict[str, Any]) -> str:
    inner = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else row
    return str(inner.get("id") or inner.get("unit_id") or "L-unknown-0")


class SolverRegistry:
    def __init__(self, solvers_dir: Path) -> None:
        self.solvers_dir = solvers_dir
        self.solvers: list[SolverSpec] = self._discover()

    def _discover(self) -> list[SolverSpec]:
        specs: list[SolverSpec] = []
        if not self.solvers_dir.is_dir():
            return specs
        for manifest in sorted(self.solvers_dir.glob("*/solver.json")):
            data = json.loads(manifest.read_text(encoding="utf-8"))
            specs.append(
                SolverSpec(
                    name=data["name"],
                    family=data.get("family", data["name"]),
                    description=data.get("description", ""),
                    match_regex=data["match_regex"],
                    command=tuple(data["command"]),
                    build=tuple(data.get("build") or ()),
                    timeout_s=int(data.get("timeout_s", 120)),
                    directory=manifest.parent,
                )
            )
        return specs

    def match(self, row: dict[str, Any]) -> list[SolverSpec]:
        return [s for s in self.solvers if s.matches(row)]

    def build_all(self) -> list[tuple[str, bool, str]]:
        results: list[tuple[str, bool, str]] = []
        for s in self.solvers:
            if not s.build:
                results.append((s.name, True, "pure-python (no build needed)"))
                continue
            proc = subprocess.run(
                list(s.build),
                cwd=str(s.directory),
                capture_output=True,
                text=True,
            )
            ok = proc.returncode == 0
            msg = "built" if ok else (proc.stderr.strip() or proc.stdout.strip() or f"rc={proc.returncode}")
            results.append((s.name, ok, msg))
        return results

    def run(self, spec: SolverSpec, row_path: Path, out_dir: Path) -> SolveResult:
        out_dir.mkdir(parents=True, exist_ok=True)
        cmd = [
            tok.replace("{row}", str(row_path.resolve())).replace("{out_dir}", str(out_dir.resolve()))
            for tok in spec.command
        ]
        t0 = time.monotonic()
        try:
            proc = subprocess.run(
                cmd,
                cwd=str(spec.directory),
                capture_output=True,
                text=True,
                timeout=spec.timeout_s,
            )
        except subprocess.TimeoutExpired:
            return SolveResult(
                ok=False,
                solver=spec.name,
                lean_path=None,
                elapsed_s=time.monotonic() - t0,
                stdout="",
                stderr="",
                reason=f"solver timeout after {spec.timeout_s}s",
            )

        elapsed = time.monotonic() - t0
        if proc.returncode != 0:
            reason = (proc.stderr.strip() or proc.stdout.strip() or f"rc={proc.returncode}")[:300]
            return SolveResult(False, spec.name, None, elapsed, proc.stdout, proc.stderr, reason)

        m = re.search(r"^OK\s+(\S+)", proc.stdout, re.MULTILINE)
        if not m:
            return SolveResult(
                False,
                spec.name,
                None,
                elapsed,
                proc.stdout,
                proc.stderr,
                "solver returned 0 without 'OK <path>'",
            )
        lean_path = Path(m.group(1))
        if not lean_path.is_absolute():
            lean_path = (spec.directory / lean_path).resolve()
        if not lean_path.is_file():
            return SolveResult(False, spec.name, None, elapsed, proc.stdout, proc.stderr, f"missing output {lean_path}")
        return SolveResult(True, spec.name, lean_path, elapsed, proc.stdout, proc.stderr)
