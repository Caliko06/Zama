"""Multi-node SSH fleet manager with deterministic work partitioning."""
from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import subprocess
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
