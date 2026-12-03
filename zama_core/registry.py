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
    priority: int = 100

    def matches(self, row: dict[str, Any]) -> bool:
        blob = row_statement_text(row)
        return re.search(self.match_regex, blob, re.DOTALL | re.MULTILINE) is not None

    def build_targets(self) -> list[Path]:
        """Return all expected native binary paths inferred from `-o <out>` in `build`."""
        if not self.build:
            return []
        targets: list[Path] = []
        if len(self.build) >= 3 and self.build[0] in ("sh", "bash") and self.build[1] == "-c":
            for m in re.finditer(r"(?:^|\s)-o\s+(\S+)", self.build[2]):
                targets.append(self.directory / m.group(1))
            return targets
        for i, tok in enumerate(self.build):
            if tok == "-o" and i + 1 < len(self.build):
                targets.append(self.directory / self.build[i + 1])
        return targets

    def build_target(self) -> Path | None:
        """Return primary expected native binary path inferred from `-o <out>` in `build`, if any."""
        targets = self.build_targets()
        return targets[0] if targets else None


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
    def __init__(self, solvers_dir: Path, auto_waves_path: Path | None = None) -> None:
        self.solvers_dir = solvers_dir
        self.auto_waves_path = auto_waves_path
        self.solvers: list[SolverSpec] = self._discover()
        self.auto_routes: list[tuple[str, SolverSpec]] = self._load_auto_routes()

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
                    priority=int(data.get("priority", 100)),
                )
            )
        specs.sort(key=lambda s: (s.priority, s.name))
        return specs

    def _load_auto_routes(self) -> list[tuple[str, SolverSpec]]:
        if self.auto_waves_path is None or not self.auto_waves_path.is_file():
            return []
        try:
            entries = json.loads(self.auto_waves_path.read_text(encoding="utf-8"))
        except Exception:
            return []
        if not isinstance(entries, list):
            return []
        by_name = {s.name: s for s in self.solvers}
        routes: list[tuple[str, SolverSpec]] = []
        for entry in entries:
            if not isinstance(entry, dict):
                continue
            spec = by_name.get(str(entry.get("solver") or ""))
            rx = str(entry.get("match_regex") or "")
            if spec and rx:
                routes.append((rx, spec))
        return routes

    def reload(self) -> None:
        """Hot-reload solver manifests and autoprobe-discovered wave routes."""
        self.solvers = self._discover()
        self.auto_routes = self._load_auto_routes()

    def match(self, row: dict[str, Any]) -> list[SolverSpec]:
        matched: list[SolverSpec] = [s for s in self.solvers if s.matches(row)]
        seen = {s.name for s in matched}
        if self.auto_routes:
            blob = row_statement_text(row)
            for rx, spec in self.auto_routes:
                if spec.name in seen:
                    continue
                try:
                    if re.search(rx, blob, re.DOTALL | re.MULTILINE):
                        matched.append(spec)
                        seen.add(spec.name)
                except re.error:
                    continue
        matched.sort(key=lambda s: (s.priority, s.name))
        return matched

    def build_one(self, s: SolverSpec) -> tuple[bool, str]:
        """Run a solver's build command; fail if any declared `-o` target is missing afterwards."""
        if not s.build:
            return True, "pure-python (no build needed)"
        try:
            proc = subprocess.run(list(s.build), cwd=str(s.directory), capture_output=True, text=True)
        except FileNotFoundError as exc:
            return False, f"compiler not found ({exc.filename})"
        if proc.returncode != 0:
            return False, proc.stderr.strip() or proc.stdout.strip() or f"rc={proc.returncode}"
        missing = [str(t.relative_to(s.directory)) for t in s.build_targets() if not t.is_file()]
        return (False, f"missing outputs: {', '.join(missing)}") if missing else (True, "built")

    def build_all(self) -> list[tuple[str, bool, str]]:
        return [(s.name, *self.build_one(s)) for s in self.solvers]

    def build_missing(self) -> list[tuple[str, bool, str]]:
        """Compile only native solvers whose output binary is missing."""
        results: list[tuple[str, bool, str]] = []
        for s in self.solvers:
            if not s.build:
                continue
            targets = s.build_targets()
            if targets and all(t.is_file() for t in targets):
                continue
            try:
                proc = subprocess.run(
                    list(s.build),
                    cwd=str(s.directory),
                    capture_output=True,
                    text=True,
                )
                ok = proc.returncode == 0
                msg = "built" if ok else (proc.stderr.strip() or proc.stdout.strip() or f"rc={proc.returncode}")
            except FileNotFoundError as exc:
                ok = False
                msg = f"compiler not found ({exc.filename})"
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
