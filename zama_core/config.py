"""Configuration loader for Zama (.env + process environment)."""
from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Config:
    root: Path
    pnp_repo: Path
    pnp_handle: str
    pnp_model: str
    ledger_path: Path
    runs_dir: Path
    ai_providers: tuple[str, ...]
    ollama_host: str
    ollama_model: str
    openai_base_url: str
    openai_api_key: str
    openai_model: str
    remote_worker: str
    fleet_spec: str
    mode: str = "balanced"
    min_points: int = 0


def _parse_env_file(path: Path) -> dict[str, str]:
    vals: dict[str, str] = {}
    if not path.is_file():
        return vals
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        k = k.strip()
        v = v.strip()
        if len(v) >= 2 and v[0] == v[-1] and v[0] in ("'", '"'):
            v = v[1:-1]
        vals[k] = v
    return vals


def load_config(root: Path | None = None) -> Config:
    root_dir = (root or Path(__file__).resolve().parent.parent).resolve()
    file_env = _parse_env_file(root_dir / ".env")
    # Exported so solver subprocesses (which only see os.environ) get the same values as Zama itself.
    for env_key in ("ZAMA_SSH_KEY", "ZAMA_SLOTS", "ZAMA_AIR_SLOTS", "ZAMA_STAGE_HOURS",
                    "ZAMA_ONEGEN", "ZAMA_T2GEN", "ZAMA_CLAIMED_FILE", "ZAMA_LEAN_MEM_MB",
                    "ZAMA_MODE", "ZAMA_MIN_POINTS"):
        if file_env.get(env_key) and env_key not in os.environ:
            os.environ[env_key] = file_env[env_key]

    def get(key: str, default: str = "") -> str:
        if key in os.environ:
            return os.environ[key]
        return file_env.get(key, default)

    def resolve_path(raw: str, default_rel: str) -> Path:
        p = Path(raw or default_rel).expanduser()
        return p if p.is_absolute() else (root_dir / p).resolve()

    providers_raw = get("ZAMA_AI_PROVIDERS", "")
    providers = tuple(p.strip().lower() for p in providers_raw.split(",") if p.strip())

    pnp_repo = resolve_path(get("PNP_REPO", "../pequalnp"), "../pequalnp")
    os.environ.setdefault("PNP_REPO", str(pnp_repo))  # solvers (value7/w7.py) read the Lean toolchain from here

    mode = (get("ZAMA_MODE", "balanced") or "balanced").strip().lower()
    raw_min_pts = get("ZAMA_MIN_POINTS", "").strip()
    try:
        min_points = int(raw_min_pts) if raw_min_pts else (10000 if mode == "heavy" else 0)
    except ValueError:
        min_points = 10000 if mode == "heavy" else 0

    return Config(
        root=root_dir,
        pnp_repo=pnp_repo,
        pnp_handle=get("PNP_HANDLE", ""),
        pnp_model=get("PNP_MODEL", "deterministic") or "deterministic",
        ledger_path=resolve_path(get("ZAMA_LEDGER", "ledger.sqlite"), "ledger.sqlite"),
        runs_dir=resolve_path(get("ZAMA_RUNS_DIR", "runs"), "runs"),
        ai_providers=providers,
        ollama_host=get("OLLAMA_HOST", "http://127.0.0.1:11434").rstrip("/"),
        ollama_model=get("OLLAMA_MODEL", "qwen2.5-coder:14b"),
        openai_base_url=get("OPENAI_BASE_URL", "").rstrip("/"),
        openai_api_key=get("OPENAI_API_KEY", ""),
        openai_model=get("OPENAI_MODEL", ""),
        remote_worker=get("ZAMA_REMOTE_WORKER", ""),
        fleet_spec=get("ZAMA_FLEET", ""),
        mode=mode,
        min_points=min_points,
    )
