"""Families the pipeline races. ONE entry per family; famfeed.py reads this list, nothing else needs to change.

Generator contract (every family): `python3 <gen> <row.json> <out_dir>` writes one finished .lean and prints
`OK <path> k=<k>` (k=0 for prove units). Exit != 0 or no OK line = GEN_FAIL. famfeed kills it after `cap` seconds.
ahead.py then lints, runs `pnp.sh check` (Mini 4 slots / Air 5 slots) and `pnp.sh submit`.

Add a new family:
  1. build/verify its generator by hand on one unit: `python3 sol/<gen>.py work/<U>.row.json /tmp/x` -> OK line,
     then `tools/pnp.sh check <U>` passes in a clone. (Copy a rival's merged PR as template when one exists.)
  2. add an entry below (title regex from the desk title, kind as the board shows it or None for any kind).
  3. `./up.sh` (or just wait: the watchdog restarts famfeed within 60 s after you kill it).
"""
import os
SOL = os.environ.get("PNP_SOL", os.path.join(os.path.dirname(os.path.abspath(__file__)), "sol"))

FAMILIES = [
    dict(name="findc55",     # WAVE b2e74468a5 (2026-12-03 21:48): "Find a circuit of at most N gates for five-by-five table T" (ReadsBack 10)
         title=r"^Find a circuit of at most \d+ gates for five-by-five table \d+$",
         kind="prove", gen=f"{SOL}/findc55gen.py", air="findc55gen.py",
         env={"FINDC55_CGP_T": "4.0", "FINDC55_SPLIT_T": "4.0", "FINDC55_THREADS": "8"},
         workers=8, cap=45, lease_value=False, no_lease=True),
    dict(name="findc6",      # WAVE ff3125fd8c (2026-12-03): "Find a circuit of at most N gates for six-input table T" (HasCircuitSize 6)
         title=r"^Find a circuit of at most \d+ gates for six-input table \d+$",
         kind="prove", gen=f"{SOL}/findc6gen.py", air="findc6gen.py",
         env={"FINDC6_CGP_T": "2.5", "FINDC6_SAT_T": "8.0"},
         workers=6, cap=18, lease_value=False, no_lease=True),
    dict(name="refutec6",    # TWIN FLIP of ff3125fd8c (~110 units, 13.4k pts) + 6-input LB/refute waves (lowu_gen 0.03s + v6front 0.2s on Mini+Air)
         title=r"^(?:(?:It is false that:\s*|False:\s*)?Find a circuit of at most \d+ gates for six-input table \d+|Six-input (?:truth )?table \d+ (?:has no|needs more than|needs at least|requires at least) (?:\d+|[a-z]+) (?:AND/OR/NOT )?(?:circuit |gates))",
         kind="refute", gen=f"{SOL}/refutec6gen.py", air="refutec6gen.py",
         env={"V6_LOWU_MS": "2500", "REF6_MAX_LAYER": "2048", "REF6_MAX_STATES": "4500"},
         workers=10, cap=30, lease_value=False, no_lease=True),
    dict(name="child6lb",    # Explicit prove-form 6-input lower-bound waves (∀ t, HasCircuitSize 6 ... t -> V <= t) via dual lowu_gen + v6front
         title=r"^(?:Prove a \d+-gate lower bound for six-input table \d+|Six-input (?:truth )?table \d+ (?:needs|requires) at least \d+ (?:AND/OR/NOT )?gates)",
         kind="prove", gen=f"{SOL}/refutec6gen.py", air="refutec6gen.py",
         env={"V6_LOWU_MS": "2500", "REF6_MAX_LAYER": "2048", "REF6_MAX_STATES": "4500"},
         workers=8, cap=30, lease_value=False, no_lease=True),
    dict(name="value6",      # WAVE L-meta-127170..130520 (2026-12-02): "The six-input function with table T has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller" (vmax=11..14, k=11..12)
         title=r"^The six-input function with table \d+ has an AND/OR/NOT circuit of fan-in two",
         kind="value", gen=f"{SOL}/value6gen.py", air="value6gen.py",
         env={"V6_LOWU_MS": "2500", "V6_CGP_T": "8.0", "V6_CGP_THREADS": "2"},
         workers=4, cap=25, lease_value=True, sort_vmax=True, max_vmax=14),   # self-contained LB-first lowu_gen + mt cgp6_fast on Mini + Air
    dict(name="value7",      # "The 7-input function with table T has ... at most VALUE gates, and none smaller"
         title=r"^The 7-input function with table \d+ has an AND/OR/NOT circuit",
         kind="value",
         gen=f"{SOL}/gen7.py",           # willakone-style LRAT-free cut proof + ub7 CGP circuit; 9-26 s per unit
         air="gen7.py",                  # odd unit ids generate on the Air (~/sol, synced by up.sh)
         workers=12, cap=75, lease_value=True),
    dict(name="value7slow",  # second pass on value7 GEN_FAILs (2026-11-30: 55 offerable value7 left, all failed the 75 s pass): longer CGP for a tighter ub
         title=r"^The 7-input function with table \d+ has an AND/OR/NOT circuit",
         kind="value", gen=f"{SOL}/gen7.py", air="gen7.py", env={"UB_T": "60"}, again=True,
         workers=6, cap=240, lease_value=True),
    dict(name="inc7",        # "Increasing seven-input function with table T: each fan-in-two AND/OR/NOT circuit ..."
         title=r"^Increasing seven-input function with table \d+: each fan-in-two AND/OR/NOT circuit",
         kind=None,
         gen=f"{SOL}/kgen.py",           # koolkao template, monotone CGP + native kids search; 11-26 s per unit
         air="kgen.py",                  # Air + Mini: 143 offerable inc7 on 2026-11-30 15:30, gen is the bottleneck
         workers=10, cap=75, lease_value=True),
    dict(name="inc7slow",        # "Increasing seven-input function with table T: each fan-in-two AND/OR/NOT circuit ..."
         title=r"^Increasing seven-input function with table \d+: each fan-in-two AND/OR/NOT circuit",
         kind=None,
         gen=f"{SOL}/kgen.py",           # koolkao template, monotone CGP + native kids search; 11-26 s per unit
         air="kgen.py",                  # second pass: K=m-3 search often needs >180 s (L-meta-114679: >200 s), first pass caps at 75 s
         workers=6, cap=600, again=True, lease_value=True),
    dict(name="onenot8",     # "At fan-in two, one NOT gate saves nothing on edges ..." (8 vertices; the 2026-12-01 06:00 wave)
         title=r"^At fan-in two, one NOT gate saves nothing on edges",
         kind="prove", gen=f"{SOL}/onegen.py", air=None,   # on8s/gen.py already sends 3 of 4 witness searches to the Air
         workers=4, cap=320, lease_value=False),
    # DISABLED (2026-12-03): hull was 0/78 (100% GEN_FAIL) in famfeed.log.
    # dict(name="hull", ...),
    dict(name="onerow",      # "On one active row and one active column, table N needs exactly VALUE ..." (5x5, 25 inputs; wave of 2026-12-01 10:42)
         title=r"^On one active row and one active column, table \d+ needs exactly VALUE",
         kind="value", gen=f"{SOL}/valuegen_one.py", air="valuegen_one.py",   # exact minimum in C++ (sol/ra/minc), Mini (even) + Air M5 (odd)
         workers=12, cap=40, lease_value=True),
    dict(name="onerowl",     # second pass on onerow k=10..11 via LiveL+gkey (sol/ra/one_livel), 2.5s gen, 83-100s Lean check
         title=r"^On one active row and one active column, table \d+ needs exactly VALUE",
         kind="value", gen=f"{SOL}/valuegen_onel.py", air="valuegen_onel.py",
         env={"ONE_LIVEL_MAXK": "11", "ONE_LIVEL_CGP_T": "3.0"},
         workers=6, cap=35, again=True, lease_value=True),
    dict(name="sixrow",      # "Six-by-six table N on one active row and one active column needs exactly VALUE ... No NOT." (6x6 monotone; wave of 2026-12-01 11:21)
         title=r"^Six-by-six table \d+ on one active row and one active column needs exactly VALUE",
         kind="value", gen=f"{SOL}/valuegen_sixp.py", air="valuegen_sixp.py",   # homomorphic projection (6x6->RxC, d=1..5 forced inputs) + BST DAG in C++ (sol/ra/minc6p)
         env={"SIX_MAXDEAD": "6000", "MINC6P_T": "18"},
         workers=12, cap=30, lease_value=True, sort_vmax=True, max_vmax=18),
    # DISABLED (2026-12-03): sixrow2 was 0/139 (100% GEN_FAIL) in famfeed.log; sixrowl handles sixrow GEN_FAILs (47 INBOX).
    # dict(name="sixrow2", ...),
    dict(name="sixrowl",     # LiveL+gkey+imp_of_chk on sixrow GEN_FAILs (k=13..17): 5/10 hit rate, 2.5-6.4s gen, 75-85s Lean check
         title=r"^Six-by-six table \d+ on one active row and one active column needs exactly VALUE",
         kind="value", gen=f"{SOL}/valuegen_sixl.py", air="valuegen_sixl.py",
         env={"SIXL_T": "20"},
         workers=6, cap=35, again=True, lease_value=True, sort_vmax=True, max_vmax=20),
    dict(name="sixrowl_hi",  # LiveL+gkey on unseen sixrow units (vmax=19..24 that sixrow skipped)
         title=r"^Six-by-six table \d+ on one active row and one active column needs exactly VALUE",
         kind="value", gen=f"{SOL}/valuegen_sixl.py", air="valuegen_sixl.py",
         env={"SIXL_T": "20"},
         workers=4, cap=35, lease_value=True, sort_vmax=True, max_vmax=24),
    dict(name="oneside",     # "It is false that: One-a-side promise: the a by b bipartite graph ... at most k gates": posted reserved, rivals PR in 2-4 min
         title=r"^It is false that: One-a-side promise: the \d+ by \d+ bipartite graph",
         kind="refute", gen=f"{SOL}/onesidegen.py", air=None, workers=6, cap=20, lease_value=False,
         race=("reserved",), no_lease=True),   # the desk leases a reserved unit to nobody
    dict(name="twolit",      # "It is false that: The two-lit function of the graph H on N points ... at most K gates"
         title=r"^It is false that: The two-lit function of the graph H on \d+ points with mask \d+ on shared wires has an AND/OR/NOT circuit of fan-in two with at most \d+ gates$",
         kind="refute", gen=f"{SOL}/twolitgen.py", air=None, workers=6, cap=25, lease_value=False,
         race=("reserved",), no_lease=True),
    dict(name="andcount",    # "Partial-function AND count of the graph on N vertices with edges ...: every circuit has at least k gates": 19 zero-PR reserved units (760 pts), 5.5s check via |MIS| <= 2^size
         title=r"^Partial-function AND count of the graph on \d+ vertices with edges .+: every circuit has at least \d+ gates$",
         kind="prove", gen=f"{SOL}/andcountgen.py", air=None, workers=6, cap=25, lease_value=False,
         race=("reserved",), no_lease=True),
    dict(name="six6ub",      # WAVE 02a49509f4 (2026-12-03 00:22 burst, 72 units): "Six-input truth table T has an AND/OR/NOT circuit with
         # at most K gates" -> witness from row sketch (re-evaluated on 64 inputs) else ra/cgp6_fast; ReplayCol + decide +kernel, Lean 5-11 s.
         title=r"^Six-input truth table \d+ has an AND/OR/NOT circuit with at most \d+ gates$",
         kind=None, gen=f"{SOL}/six6ub.py", air=None, workers=4, cap=30, lease_value=False),
    dict(name="mono6lb",     # WAVE c5c0a469a0 (2026-12-03 00:13, sheganinans): "Prove a N-gate lower bound for six-by-six table T with
         # monotone AND/OR gates" -> ra/mono6lb (six_livel lower-bound half), <0.2 s; L-meta-133851 Lean-verified 23.9 s (N=12).
         title=r"^Prove a \d+-gate lower bound for six-by-six table \d+ with monotone AND/OR gates$",
         kind=None, gen=f"{SOL}/mono6lb.py", air=None, workers=4, cap=30, lease_value=False),
    dict(name="foud6lb",     # WAVE e20cca7e43 + ad6744a140 + "Fourteen gates are necessary..." (L-meta-136086):
         # "Prove a L-gate lower bound for six-by-six table T with unrestricted NOT gates | with at most one NOT [gate]"
         # or "<Word/N> gates are necessary to read six-by-six table T with one NOT allowed".
         title=r"^(?:Prove a \d+-gate lower bound for six-by-six table \d+ with (?:unrestricted NOT gates|at most one NOT(?: gate)?)|(?:[A-Z][a-z]+|\d+) gates are necessary to read six-by-six table \d+ with (?:one NOT allowed|at most one NOT(?: gate)?|unrestricted NOT gates))$",
         kind=None, gen=f"{SOL}/foud6lb.py", air=None, workers=4, cap=45, lease_value=False),
    dict(name="foud6ub",     # 6x6 upper-bound child waves: "Find a circuit..." OR "Six-by-six table T has a [monotone] fan-in-two [with at most ...] circuit..."
         title=r"^(?:Find a circuit of at most \d+ gates for six-by-six table \d+ with (?:at most one NOT gate|unrestricted NOT gates|monotone AND/OR gates)|Find a \d+-gate fan-in-two circuit with at most one NOT for 6x6 matrix \d+|Six-by-six table \d+ has a (?:monotone )?fan-in-two (?:with at most (?:one|two|\d+) NOTs? )?circuit with at most \d+ gates on one active row and one active column)$",
         kind=None, gen=f"{SOL}/foud6ub.py", air=None, workers=4, cap=45, lease_value=False),
    dict(name="side5",       # WAVE 2026-12-03 (rival waves a5562d212d / 36c193ab4e, 43 units, prove+refute): "Side-five table T: an|no AND/OR/NOT
         # circuit of at most N gates, fan-in two, earlier wires ..." -> exact minimum from sol/ra/minc (0.01-15 s), witness + decide.
         # A prove unit whose minimum exceeds N is false (desk marks it refutation_waits): GEN_FAIL, never sent.
         title=r"^Side-five table \d+: (?:an|no) AND/OR/NOT circuit of at most \d+ gates",
         # MINC_T 60: measured 2026-12-03, the 20 s default timed out on 9; at 60 s minc finishes the bound-11/12 ones in 20-42 s.
         kind=None, gen=f"{SOL}/side5gen.py", air=None, workers=4, cap=80, lease_value=False, env={"MINC_T": "60"}),
    dict(name="t2b",         # Table 2 units t2feed gave up on (GEN_FAIL under load, masked as "template proves 13/14"); gen_t2 rerun alone
         title=r"^Table \d+: for the monotone six-input",
         kind="prove", gen=f"{SOL}/t2again.py", air=None,   # skips any unit ahead.log already names: no duplicates with t2feed
         workers=4, cap=120, lease_value=False),
    dict(name="cover6",      # "Six-bit table with low word L and high word H has an exact cover by at most K axis-aligned subcubes" (wave e398a76e46, 2026-12-01 16:37)
         title=r"^Six-bit table with low word \d+ and high word \d+ has an exact cover by at most \d+ axis-aligned subcubes",
         kind="prove", gen=f"{SOL}/covergen.py", air=None,   # primes + exact min cover, 0.03 s; Lean check 55 s / 2 GB (L-lib-5293)
         workers=4, cap=30, lease_value=False),
    dict(name="notcover6",   # "Six-bit table with low word L and high word H is not the union of at most K possibly overlapping axis-aligned subcubes" (2026-12-01 18:46 twin wave, 512 rows)
         title=r"^Six-bit table with low word \d+ and high word \d+ is not the union of at most \d+ possibly overlapping axis-aligned subcubes",
         kind=None, gen=f"{SOL}/notcovergen.py", air=None,   # clique (5s Lean) + LP-dual fallback; 0.02 s gen
         workers=12, cap=25, lease_value=False),
    dict(name="twonot",      # WAVE 3a92d52eaf (2026-12-02/03, recurring): "Six-input table T requires at least two NOT gates" -> sol/twonotgen.py:
         # Markov 1,0,1,0 chain + grayboywilliams' two_not_floor (PR #155759). Mini-only: the Air clones lack MarkedInversionRank.olean.
         title=r"^Six-input table \d+ requires at least two NOT gates$",
         kind=None, gen=f"{SOL}/twonotgen.py", air=None,
         workers=4, cap=20, lease_value=False),
    dict(name="misref8",     # WAVE 76d4513fe1 (2026-12-03, ~580 units, 135 with N=3 closable): "Eight-vertex <edges>: MIS partial function needs
         # more than N monotone ANDs" (refute) -> sol/misrefgen.py: |MIS(G)| <= 2^C.size lemma + MIS finset by decide +kernel; skips |MIS| <= 2^N.
         title=r"^Eight-vertex [\d\- ]+: MIS partial function needs more than \d+ monotone ANDs$",
         kind="refute", gen=f"{SOL}/misrefgen.py", air=None,
         workers=4, cap=30, lease_value=False, no_lease=True),
    dict(name="mis8cube",    # Second pass on misref8 |MIS|=8 (350+ units = ~11k pts): exact bijective hypercube-3 all-active obstruction (14s Lean check)
         title=r"^Eight-vertex [\d\- ]+: MIS partial function needs more than 3 monotone ANDs$",
         kind="refute", gen=f"{SOL}/mis8cubegen.py", air=None,
         workers=4, cap=30, again=True, lease_value=False, no_lease=True),
    dict(name="misub",       # WAVE a8ab3c4d3a (2026-12-03 14:50, ~500 units): "Eight-vertex <edges>: MIS partial function has a monotone circuit
         # with at most N ANDs" -> sol/misubgen.py: kissat over AndCountCircuit 8 (all MIS + one-vertex extensions), explicit circuit + decide +kernel.
         # Most rows are FALSE (|MIS| > 2^N instant skip; census 16/480 N=3 SAT); L-meta-137224 Lean rc=0 in 24 s.
         title=r"^Eight-vertex [0-9 -]+: MIS partial function has a monotone circuit with at most \d+ ANDs$",
         kind="prove", gen=f"{SOL}/misubgen.py", air=None, env={"MISUB_TIMEOUT": "25"},
         workers=4, cap=30, lease_value=False, no_lease=True),
    dict(name="miskill",     # WAVE 76d4513fe1 refute, |MIS| <= 8, ~339/425 units: generic two_deg3_kill (rival L-meta-137195 file, verbatim head) +
         # certificate (adjacent a,b; MIS avoiding both; 3 MIS with a, 3 with b). 38 KB; L-meta-137275 Lean rc=0 21 s (Air). misrup skips these.
         title=r"^Eight-vertex [0-9 -]+: MIS partial function needs more than 3 monotone ANDs$",
         kind="refute", gen=f"{SOL}/miskill.py", air=None, workers=4, cap=20, lease_value=False, no_lease=True),
    dict(name="misrup",      # WAVE 76d4513fe1 refute, |MIS| <= 8 (misref8 owns > 8): RUP-in-Lean (rival L-meta-137781 checker verbatim) + per-unit
         # row core + cadical LRAT -> packed trace, Python clone of RUP.checkW pre-checks; F via #eval on the Air. L-meta-137093 Lean rc=0 31 s (Air).
         title=r"^Eight-vertex [0-9 -]+: MIS partial function needs more than 3 monotone ANDs$",
         kind="refute", gen=f"{SOL}/misrup.py", air=None, workers=4, cap=150, lease_value=False, no_lease=True),
    dict(name="c4eng",       # "Ten-vertex C4-free <E>: fan-in-two AND/OR/NOT circuit needs at least N gates" (prove) -> sol/c4enggen.py:
         # Adaptive hash-sliced rt1+root + min-weight positive witness selection; unlocks N=16..19 on Mini + MacBook Air M5.
         title=r"^Ten-vertex C4-free [0-9 -]+: fan-in-two AND/OR/NOT circuit needs at least \d+ gates$",
         kind="prove", gen=f"{SOL}/c4enggen.py", air="c4enggen.py", env={"C4ENG_MAXN": "19", "C4ENG_SPLIT": "1"},
         workers=6, cap=45, lease_value=False, no_lease=True),
    # DISABLED (2026-12-03): optimal6 was 0/109 in production (GEN_FAIL on all D=4 & NOT-bounded), burning Mini+Air CPU.
    # dict(name="optimal6", ...),
    dict(name="foud6_anynot", # VIRGIN WAVE 2e36cb30f3: 6x6 unrestricted NOTs (vmax<=14 = 83% hit rate in 0.3-3.5s; vmax>=15 aborts at 80k nodes)
         title=r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading earlier wires",
         kind="value", gen=f"{SOL}/foud6gen.py", air="foud6gen.py",
         env={"FOUD6_BUDGET": "28", "FOUD6_MAX_NODES": "100000"},
         workers=12, cap=40, lease_value=True, sort_vmax=True, max_vmax=14),
    dict(name="foud6_2not",  # VIRGIN WAVE: "Six-by-six table N needs exactly VALUE AND/OR/NOT gates with at most two NOTs..." (79 units, vmax 7..13, 100-110 pts)
         title=r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates with at most two NOTs",
         kind="value", gen=f"{SOL}/foud6gen.py", air="foud6gen.py",
         env={"FOUD6_BUDGET": "18", "FOUD6_MAX_NODES": "100000"},
         workers=12, cap=25, lease_value=True, sort_vmax=True, max_vmax=20),
    dict(name="foud6",       # "Six-by-six table N needs exactly VALUE AND/OR/NOT gates with at most one NOT..." (wave 0aca577831, 112+ offerable, 117-162 pts)
         title=r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates with at most one NOT",
         kind="value", gen=f"{SOL}/foud6gen.py", air="foud6gen.py",
         env={"FOUD6_BUDGET": "20", "FOUD6_MAX_NODES": "100000"},
         workers=8, cap=30, lease_value=True, sort_vmax=True, max_vmax=24),
    dict(name="foud6_anynot_split", # Unified cert6 + 2-gate meet-in-the-middle CGP + multi-lane rootFree_split cascade!
         title=r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading earlier wires",
         kind="value", gen=f"{SOL}/foud6val_cert.py", air=None,
         env={"FOUD6VAL_BUDGET": "28", "FOUD6SPLIT_MAX_NODES": "80000"},
         workers=6, cap=45, again=True, lease_value=True, sort_vmax=True, max_vmax=20),
    dict(name="foud6_anynot_hi", # First-pass on unseen foud6_anynot vmax=15..20 (107 FREE units = 1.38M pts!)
         title=r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading earlier wires",
         kind="value", gen=f"{SOL}/foud6val_cert.py", air=None,
         env={"FOUD6VAL_BUDGET": "28", "FOUD6SPLIT_MAX_NODES": "80000"},
         workers=6, cap=45, lease_value=True, sort_vmax=True, max_vmax=20),
    dict(name="mod4hull",    # WAVE 13711cba94: "Every bit comparison leaves an inexact mod-four hull for N-bit codes ..." (0.003s ZMod 4 sublattice witness)
         title=r"^Every bit comparison leaves an inexact mod-four hull for ",
         kind="refute", gen=f"{SOL}/mod4hullgen.py", air=None,
         workers=6, cap=20, lease_value=False),
    dict(name="foud6nb",     # second pass on foud6 (1-NOT) GEN_FAILs using exact notBudget<=1 + root-splitting (ra/foud6nb: 50% K=13 LB vs 0% in ra/foud6)
         title=r"^Six-by-six table \d+ needs exactly VALUE AND/OR/NOT gates with at most one NOT",
         kind="value", gen=f"{SOL}/foud6nbgen.py", air=None,
         env={"FOUD6NB_BUDGET": "30"},
         workers=4, cap=45, again=True, lease_value=True, sort_vmax=True, max_vmax=16),
]

import os, json

AUTO_FAMILIES_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "auto_families.json")


def load_auto_families():
    if not os.path.exists(AUTO_FAMILIES_PATH):
        return []
    try:
        raw = json.load(open(AUTO_FAMILIES_PATH))
        return raw if isinstance(raw, list) else []
    except Exception:
        return []
