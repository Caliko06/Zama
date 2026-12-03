"""Live wave radar and rival-PR triage engine (Shipping newfam + triage_radar parity, zero-429).

Reads the shared board cache (`runs/board_cache.json`) written by `race.py` so it never adds
rate-limit pressure to pequalnp.com. Joins uncovered board waves with recent GitHub PRs,
captures compact rival `.lean` templates, and writes `runs/waves.txt`, `runs/waves.json`,
and per-wave `runs/triage/<wave_hash>/DOSSIER.md`.
"""
from __future__ import annotations

import datetime
import json
import os
import re
import subprocess
import time
from pathlib import Path
from typing import Any

from .autoprobe import wave_hash
from .config import Config
from .distill import family_signature
from .race import DEFAULT_UPSTREAM_GH, fetch_board, fetch_claimed_units_cached
from .registry import SolverRegistry, row_unit_id

MAX_TEMPLATE_BYTES = 450_000


def _fetch_recent_prs(upstream_repo: str = DEFAULT_UPSTREAM_GH, limit: int = 80, timeout_s: int = 20) -> list[dict[str, Any]]:
    try:
        proc = subprocess.run(
            [
                "gh", "pr", "list",
                "--repo", upstream_repo,
                "--state", "all",
                "--limit", str(limit),
                "--json", "number,title,author,createdAt,state",
            ],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode != 0:
            return []
        data = json.loads(proc.stdout or "[]")
        return data if isinstance(data, list) else []
    except Exception:
        return []


def _download_pr_lean(upstream_repo: str, pr_number: int, dest: Path, timeout_s: int = 25) -> bool:
    if dest.is_file():
        return True
    try:
        proc = subprocess.run(
            ["gh", "pr", "diff", "--repo", upstream_repo, str(pr_number)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode != 0 or not proc.stdout:
            return False
        lines: list[str] = []
        in_lean = False
        for line in proc.stdout.splitlines():
            if line.startswith("diff --git "):
                in_lean = ".lean" in line
                continue
            if not in_lean:
                continue
            if line.startswith("+++ ") or line.startswith("--- ") or line.startswith("@@ "):
                continue
            if line.startswith("+"):
                lines.append(line[1:])
        if not lines:
            return False
        content = "\n".join(lines) + "\n"
        if len(content.encode("utf-8")) > MAX_TEMPLATE_BYTES:
            return False
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(content, encoding="utf-8")
        return True
    except Exception:
        return False


def _parse_iso_ts(ts: str) -> float:
    try:
        dt = datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
        return dt.timestamp()
    except Exception:
        return 0.0


def run_triage_once(
    cfg: Config,
    *,
    board_source: str | None = None,
    upstream_repo: str = DEFAULT_UPSTREAM_GH,
    fetch_templates: bool = True,
) -> dict[str, Any]:
    """Run one wave-radar + rival-PR triage pass using the shared board cache."""
    reg = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
    board = fetch_board(
        board_source,
        cache_path=cfg.runs_dir / "board_cache.json",
        cache_ttl_s=60.0,
    )
    claimed = fetch_claimed_units_cached(upstream_repo=upstream_repo, ttl_s=45.0)
    recent_prs = _fetch_recent_prs(upstream_repo=upstream_repo) if fetch_templates else []

    now = time.time()
    pr_by_unit: dict[str, list[dict[str, Any]]] = {}
    for pr in recent_prs:
        m = re.search(r"\b(L-[a-z]+-\d+)\b", str(pr.get("title") or ""))
        if m:
            pr_by_unit.setdefault(m.group(1), []).append(pr)

    by_wave: dict[str, dict[str, Any]] = {}
    covered_count = 0
    for row in board:
        if reg.match(row) is not None:
            covered_count += 1
            continue
        title = str(row.get("title") or "")
        sig = family_signature(row)
        wh = wave_hash(sig)
        uid = row_unit_id(row)
        w = by_wave.setdefault(
            wh,
            {
                "wave_hash": wh,
                "signature": sig,
                "title": title,
                "kind": str(row.get("kind") or ""),
                "sample_id": uid,
                "offerable": 0,
                "reserved": 0,
                "claimed": 0,
                "total": 0,
                "r15m": 0,
                "template": "",
                "unit_ids": [],
            },
        )
        w["total"] += 1
        w["unit_ids"].append(uid)
        if row.get("offerable"):
            w["offerable"] += 1
        else:
            w["reserved"] += 1
        if uid in claimed:
            w["claimed"] += 1

    tpl_dir = cfg.runs_dir / "triage" / "templates"
    for w in by_wave.values():
        rival_prs: list[dict[str, Any]] = []
        for uid in w["unit_ids"]:
            rival_prs.extend(pr_by_unit.get(uid, []))
        w["r15m"] = sum(1 for pr in rival_prs if (now - _parse_iso_ts(str(pr.get("createdAt") or ""))) <= 900.0)
        # Reuse already captured template if present
        existing = sorted(tpl_dir.glob(f"wave_{w['wave_hash']}__*.lean")) if tpl_dir.is_dir() else []
        if existing:
            w["template"] = str(existing[0])
        elif fetch_templates and rival_prs:
            pr = rival_prs[0]
            author = re.sub(r"[^A-Za-z0-9_-]", "", str((pr.get("author") or {}).get("login") or "rival"))
            num = int(pr.get("number") or 0)
            if num > 0:
                dest = tpl_dir / f"wave_{w['wave_hash']}__{author}__{num}.lean"
                if _download_pr_lean(upstream_repo, num, dest):
                    w["template"] = str(dest)

    waves_sorted = sorted(
        by_wave.values(),
        key=lambda w: (-w["r15m"], -w["offerable"], -w["total"], w["wave_hash"]),
    )

    # Write runs/waves.json & runs/waves.txt
    ts_str = time.strftime("%Y-%m-%d %H:%M:%S")
    summary = {
        "updated_at": ts_str,
        "board_total": len(board),
        "covered_units": covered_count,
        "uncovered_waves": len(waves_sorted),
        "waves": [{k: v for k, v in w.items() if k != "unit_ids"} for w in waves_sorted],
    }
    cfg.runs_dir.mkdir(parents=True, exist_ok=True)
    tmp_json = cfg.runs_dir / "waves.json.tmp"
    tmp_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_json, cfg.runs_dir / "waves.json")

    lines = [
        f"ZAMA WAVE RADAR @ {ts_str} | board={len(board)} | covered={covered_count} | uncovered_waves={len(waves_sorted)}",
        f"{'WHASH':10s} {'OFF':>4s} {'RES':>4s} {'CLM':>4s} {'R15m':>4s} {'KIND':7s} {'SAMPLE':14s} {'TEMPLATE':36s} TITLE",
        "-" * 130,
    ]
    for w in waves_sorted[:40]:
        tpl_name = Path(w["template"]).name if w["template"] else "-"
        lines.append(
            f"{w['wave_hash']:10s} {w['offerable']:4d} {w['reserved']:4d} {w['claimed']:4d} "
            f"{w['r15m']:4d} {w['kind']:7s} {w['sample_id']:14s} {tpl_name[:36]:36s} {w['title'][:75]}"
        )
    tmp_txt = cfg.runs_dir / "waves.txt.tmp"
    tmp_txt.write_text("\n".join(lines) + "\n", encoding="utf-8")
    os.replace(tmp_txt, cfg.runs_dir / "waves.txt")

    # Write per-wave DOSSIER.md for significant uncovered waves (>=3 open or rival activity)
    for w in waves_sorted:
        if w["total"] < 3 and w["r15m"] == 0:
            continue
        ddir = cfg.runs_dir / "triage" / w["wave_hash"]
        ddir.mkdir(parents=True, exist_ok=True)
        dossier = (
            f"# Wave {w['wave_hash']}\n\n"
            f"- **Sample:** `{w['sample_id']}` (`{w['kind']}`)\n"
            f"- **Open:** total={w['total']}, offerable={w['offerable']}, reserved={w['reserved']}, claimed={w['claimed']}, rival_15m={w['r15m']}\n"
            f"- **Title:** {w['title']}\n"
            f"- **Template:** `{w['template'] or 'none yet'}`\n"
            f"- **Add solver:** create `solvers/<name>/solver.json` + `solve.py`, then verify with:\n"
            f"  `./zama verify {w['sample_id']} <out.lean> --standalone`\n"
        )
        (ddir / "DOSSIER.md").write_text(dossier, encoding="utf-8")

    return summary


def run_triage(
    cfg: Config,
    *,
    board_source: str | None = None,
    once: bool = True,
    poll_s: int = 60,
) -> int:
    while True:
        try:
            s = run_triage_once(cfg, board_source=board_source)
            print(
                f"[triage] board={s['board_total']} covered={s['covered_units']} uncovered_waves={s['uncovered_waves']}",
                flush=True,
            )
        except Exception as exc:
            print(f"[triage] error: {exc}", flush=True)
        if once:
            return 0
        time.sleep(poll_s)
