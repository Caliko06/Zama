#!/usr/bin/env python3
"""predict_next.py: 4-Signal Next-Wave Predictor & Pre-Positioning Radar for pequalnp.

Predicts which problem waves will open NEXT before rivals react, combining 4 causal signals:
  1. REPO_INFRA: Newest core Lean definitions/lemmas merged into ~/pnp-slots/s3/lean/PEqualNP/{Defs,Library,MetaComplexity}
     that precede bulk Outside/ waves by 30m-12h.
  2. STAGED_DESK: Units already posted on /desk/board under reason in {reserved, held_by_desk, settled_above, twin_waiting}
     waiting to flip to offerable=true. Checks instant coverage against families.py + auto_families.json + waves.json.
  3. TWIN_FLIP: Open prove/refute waves stalling across all agents (high paused_dead + 0 PRs), which trigger the desk
     to unlock or post the opposite lower-bound/refutation twin wave.
  4. PARAM_FRONTIER: Active wave parameter boundaries (N, NOT-budget, k, vertices) where the next step-up wave is imminent.

Writes:
  - pipeline/predictions.json (machine-readable for triage/vigilante)
  - pipeline/predictions.txt  (compact operator briefing)

Usage:
  python3 -I pipeline/predict_next.py --once    # single pass + print summary
  python3 -I pipeline/predict_next.py           # daemon mode (every PREDICT_POLL_S=180s, 0.3 req/min)
"""
import hashlib, json, os, re, sys, time, urllib.request
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import families

S3_LEAN = os.path.expanduser("~/pnp-slots/s3/lean/PEqualNP")
WAVES_JSON = os.path.join(HERE, "waves.json")
OUT_JSON = os.path.join(HERE, "predictions.json")
OUT_TXT = os.path.join(HERE, "predictions.txt")
STOP_FILE = os.path.join(HERE, "STOP")
POLL_S = int(os.environ.get("PREDICT_POLL_S", "180"))


def norm_title(t: str) -> str:
    t = re.sub(r"\b[0-9a-f]{6,}\b", "HEX", t or "")
    t = re.sub(r"\b\d+\b", "N", t)
    t = re.sub(r"\[[^\]]+\]", "<LIST>", t)
    t = re.sub(r"(?:N-N\s*){2,}", "<EDGES> ", t)
    return re.sub(r"\s+", " ", t).strip()


def whash(t: str) -> str:
    return hashlib.sha1(norm_title(t).encode()).hexdigest()[:10]


def match_family(title: str, kind: str, all_fams: list) -> list[str]:
    hits = []
    for f in all_fams:
        if f.get("kind") is not None and f.get("kind") != kind:
            continue
        try:
            if re.search(f["title"], title or ""):
                hits.append(f["name"])
        except re.error:
            pass
    return hits


def scan_repo_infra(max_age_h: float = 96.0) -> list[dict]:
    if not os.path.isdir(S3_LEAN):
        return []
    cutoff = time.time() - max_age_h * 3600
    items = []
    for dp, _, fns in os.walk(S3_LEAN):
        if "Outside" in dp:
            continue
        for fn in fns:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(dp, fn)
            mt = os.path.getmtime(p)
            if mt < cutoff:
                continue
            rel = os.path.relpath(p, S3_LEAN)
            try:
                txt = open(p, encoding="utf-8", errors="ignore").read(12000)
            except OSError:
                continue
            doc_m = re.search(r"/-!(.*?)-/", txt, re.S)
            doc = re.sub(r"\s+", " ", doc_m.group(1)).strip()[:140] if doc_m else ""
            decls = re.findall(r"^(?:theorem|def|structure|inductive)\s+([A-Za-z0-9_']+)", txt, re.M)[:6]
            # Infer likely wave type + pre-action
            low = (rel + " " + doc + " " + " ".join(decls)).lower()
            if "weightband" in low or "majoritydrop" in low:
                pred = "Weight-band monotone fan-in-two collapse / majority-drop prove wave (L-lib / L-meta)"
                prep = "llmprove decide+kernel / simp + NotProfileWeightBand lemma wrapper"
            elif "halving" in low or "nots" in low:
                pred = "k-NOT halving reduction / NOT-budget lower-bound wave"
                prep = "Extend foud6nb / twonotgen to multi-NOT induction template"
            elif "restrict" in low and "two gates" in low:
                pred = "Input-restriction gate-elimination lower-bound steps (cost <= 2 gates per restricted bit)"
                prep = "Wire restriction-table generator (c4enggen / foud6split style)"
            elif "clique" in low or "approximator" in low:
                pred = "Razborov k-clique monotone approximator / sunflower arithmetic wave"
                prep = "llmprove norm_num/omega + blueprint transplant on L-lib clique rows"
            elif "replaycol" in low or "replay" in low:
                pred = "Bit-column circuit witness FIND wave (HasCircuitSize)"
                prep = "six6ub / ub6gen with ReplayCol.hasCircuitSize_of_colReplay"
            else:
                pred = f"Child wave importing PEqualNP.{rel[:-5].replace('/', '.')}"
                prep = "Watch first rival PR via newfam -> auto-blueprint transplant"
            items.append({
                "signal": "REPO_INFRA",
                "file": rel,
                "age_h": round((time.time() - mt) / 3600, 1),
                "decls": decls,
                "doc": doc,
                "predicted_wave": pred,
                "pre_action": prep,
            })
    items.sort(key=lambda x: x["age_h"])
    return items[:12]


def run_once() -> dict:
    req = urllib.request.Request("https://pequalnp.com/desk/board", headers={"User-Agent": "curl/8.7.1"})
    board = json.loads(urllib.request.urlopen(req, timeout=20).read())
    gaps = board.get("gaps", [])
    all_fams = list(families.FAMILIES) + families.load_auto_families()
    waves_db = {}
    if os.path.exists(WAVES_JSON):
        try:
            wraw = json.load(open(WAVES_JSON))
            waves_db = {w["whash"]: w for w in wraw.get("waves", [])} if isinstance(wraw, dict) else {}
        except Exception:
            pass

    # Signal 1: Repo core merges
    infra = scan_repo_infra(96.0)

    # Signal 2: Staged on desk (reserved / held_by_desk / twin_waiting / settled_above)
    staged_buckets = defaultdict(list)
    for g in gaps:
        rsn = g.get("reason")
        if rsn in ("reserved", "held_by_desk", "twin_waiting", "settled_above"):
            staged_buckets[(rsn, g.get("kind"), norm_title(g.get("title", "")))].append(g)

    staged = []
    for (rsn, kind, nt), arr in sorted(staged_buckets.items(), key=lambda kv: -len(kv[1])):
        sample = arr[0]
        fams = match_family(sample.get("title", ""), kind, all_fams)
        wh = whash(sample.get("title", ""))
        tpl = (waves_db.get(wh) or {}).get("template")
        if fams:
            status = f"READY_SOLVER({','.join(fams[:2])})"
        elif tpl:
            status = f"READY_BLUEPRINT({tpl[:28]})"
        elif sample["id"].startswith("L-lib-") and kind == "prove":
            status = "READY_LLMPROVE(decide+kernel)"
        else:
            status = "NEEDS_PRE_SOLVER"
        staged.append({
            "signal": "STAGED_DESK",
            "count": len(arr),
            "reason": rsn,
            "kind": kind,
            "level": sample.get("level"),
            "points_max": max(x.get("points", 0) for x in arr),
            "sample_id": sample["id"],
            "status": status,
            "title_pattern": nt[:95],
        })

    # Signal 3: Twin-flip candidates (stalled prove/refute waves with >=5 units & paused_dead / 0 solver coverage)
    by_pat = defaultdict(list)
    for g in gaps:
        by_pat[(g.get("kind"), norm_title(g.get("title", "")))].append(g)

    twin_flips = []
    for (kind, nt), arr in sorted(by_pat.items(), key=lambda kv: -len(kv[1])):
        if len(arr) < 8:
            continue
        pdead = sum(1 for x in arr if x.get("reason") == "paused_dead")
        rwait = sum(1 for x in arr if x.get("reason") in ("refutation_waits", "twin_primary_open"))
        fams = match_family(arr[0].get("title", ""), kind, all_fams)
        if (pdead >= 5 and not fams) or rwait >= 20:
            opp = "refute / lower-bound" if kind == "prove" else "prove / upper-bound witness"
            if "six-input table" in nt and "at most N gates" in nt:
                prep = "READY via value6 lowu_gen / ReplayCol LB once desk flips prove->refute"
            elif "MIS partial function" in nt:
                prep = "COVERED on refute side via misref8 + mis8cube + miskill + misrup"
            elif "Ten-vertex C4-free" in nt:
                prep = "COVERED on prove side via c4eng (N<=19); refute side empirically false"
            elif "optimal N-gate circuit" in nt:
                prep = "Build depth-bounded / NOT-bounded exact SAT+LB generator (optgen.py)"
            else:
                prep = f"Prepare {opp} solver before primary leases expire"
            twin_flips.append({
                "signal": "TWIN_FLIP",
                "count": len(arr),
                "paused_dead": pdead,
                "twin_gated": rwait,
                "current_kind": kind,
                "predicted_flip": opp,
                "sample_id": arr[0]["id"],
                "title_pattern": nt[:90],
                "pre_action": prep,
            })

    # Signal 4: Parametric escalations of active high-volume waves
    escalations = [
        {
            "signal": "PARAM_FRONTIER",
            "active_wave": "Ten-vertex C4-free LB (N=16..19, 400 units)",
            "next_likely": "C4-free N=20..22 or 11..12-vertex C4-free / K_{2,3}-free gate LB",
            "readiness": "c4enggen.py supports arbitrary E; bump C4ENG_MAXN=21 + parameterize n=10->12 in templates/c4eng.lean",
        },
        {
            "signal": "PARAM_FRONTIER",
            "active_wave": "Six-by-six VALUE (1-NOT, 2-NOT, any-NOT; 250+ units)",
            "next_likely": "Six-by-six depth-bounded / 3-NOT / 7x7 one-row VALUE & child LB/UB waves",
            "readiness": "foud6gen + foud6val_cert + child7lb/child7ub already in sol/; ready to wire in <2 min",
        },
        {
            "signal": "PARAM_FRONTIER",
            "active_wave": "Eight-vertex MIS monotone ANDs (k=3, ~600 units)",
            "next_likely": "Nine/Ten-vertex MIS monotone ANDs (k=4) refute wave",
            "readiness": "misrefgen (|MIS|>2^k) generalizes immediately; misrup RUP-in-Lean scales to n=9,10",
        },
        {
            "signal": "PARAM_FRONTIER",
            "active_wave": "Optimal K-gate depth<=D / NOT<=B for 6-input table (65 units open)",
            "next_likely": "More depth-4/5 & exact NOT-profile 6-input waves (paired with NotProfileWeightBand.lean)",
            "readiness": "HIGHEST ROI BUILD: combine value6 lowu_gen LB + depth/NOT-constrained Kissat witness",
        },
    ]

    report = {
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "board_offerable": board.get("offerable_now", 0),
        "staged_waves": staged[:20],
        "twin_flips": twin_flips[:10],
        "repo_infra": infra[:10],
        "param_escalations": escalations,
    }

    tmp_j = OUT_JSON + ".tmp"
    json.dump(report, open(tmp_j, "w"), indent=2)
    os.replace(tmp_j, OUT_JSON)

    lines = [
        f"NEXT-WAVE PREDICTION RADAR @ {time.strftime('%Y-%m-%d %H:%M:%S %Z')} | offerable={report['board_offerable']}",
        "=== 1. STAGED ON DESK (ABOUT TO UNLOCK: reserved / held_by_desk / twin_waiting) ===",
    ]
    for s in staged[:12]:
        lines.append(f"  {s['count']:3d}x [{s['reason']:12s}] {s['sample_id']:13s} {s['status']:32s} | {s['title_pattern']}")
    lines.append("\n=== 2. TWIN-FLIP IMMINENT (PRIMARY STALLING -> OPPOSITE WAVE OPENS) ===")
    for t in twin_flips[:6]:
        lines.append(f"  {t['count']:3d}x (dead={t['paused_dead']}, wait={t['twin_gated']}) {t['sample_id']:13s} -> {t['predicted_flip']:22s} | {t['pre_action']}")
    lines.append("\n=== 3. NEWEST CORE REPO INFRA (MERGED DEFS/HELPERS -> UPCOMING WAVES) ===")
    for r in infra[:6]:
        lines.append(f"  -{r['age_h']:4.1f}h {r['file']:34s} -> {r['predicted_wave']} | PREP: {r['pre_action']}")
    lines.append("\n=== 4. PARAMETRIC ESCALATION FRONTIER ===")
    for e in escalations:
        lines.append(f"  * {e['next_likely']} <= PREP: {e['readiness']}")

    txt = "\n".join(lines) + "\n"
    tmp_t = OUT_TXT + ".tmp"
    open(tmp_t, "w").write(txt)
    os.replace(tmp_t, OUT_TXT)
    return report


def main():
    if "--once" in sys.argv:
        run_once()
        print(open(OUT_TXT).read(), end="")
        return
    while not os.path.exists(STOP_FILE):
        try:
            run_once()
        except Exception as e:
            print(f"predict_next err: {e}", file=sys.stderr)
        for _ in range(POLL_S):
            if os.path.exists(STOP_FILE):
                break
            time.sleep(1)


if __name__ == "__main__":
    main()
