"""Multi-node SSH fleet manager with deterministic work partitioning."""
from __future__ import annotations

import hashlib
import re
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

from .registry import SolveResult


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
        return [
            "-o", "BatchMode=yes",
            "-o", "ConnectTimeout=5",
            "-o", "ControlMaster=auto",
            "-o", "ControlPath=/tmp/zama_ssh_%C",
            "-o", "ControlPersist=300",
        ]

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


def run_remote_solver(
    node: FleetNode,
    solver_name: str,
    row_path: Path,
    out_dir: Path,
    timeout_s: int,
) -> SolveResult | None:
    """Offload a deterministic solver invocation to a remote SSH FleetNode."""
    if node.is_local:
        return None
    remote_tmp = f"/tmp/zama_{row_path.stem}"
    t0 = time.monotonic()
    try:
        subprocess.run([*node.ssh_args(), f"mkdir -p {remote_tmp}"], check=True, capture_output=True, timeout=15)
        subprocess.run([*node.scp_args(), str(row_path), f"{node.target}:{remote_tmp}/row.json"], check=True, capture_output=True, timeout=15)
        proc = subprocess.run(
            [*node.ssh_args(), f"cd ~/Zama/solvers/{solver_name} && python3 solve.py {remote_tmp}/row.json {remote_tmp}"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        elapsed = time.monotonic() - t0
        if proc.returncode != 0:
            return None
        m = re.search(r"^OK\s+(\S+)", proc.stdout, re.MULTILINE)
        if not m:
            return None
        rpath = m.group(1)
        local_dst = out_dir / Path(rpath).name
        subprocess.run([*node.scp_args(), f"{node.target}:{rpath}", str(local_dst)], check=True, capture_output=True, timeout=20)
        return SolveResult(True, solver_name, local_dst, elapsed, proc.stdout, proc.stderr)
    except Exception:
        return None
    finally:
        try:
            subprocess.run([*node.ssh_args(), f"rm -rf {remote_tmp}"], capture_output=True, timeout=5)
        except Exception:
            pass
