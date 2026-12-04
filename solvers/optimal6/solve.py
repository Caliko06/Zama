#!/usr/bin/env python3
"""optimal6: "An optimal N-gate circuit [of depth at most D] for six-input table T [with at most K NOT gates]".

Exact synthesis (`vendor/opt6sat.py`), not a heuristic: the CNF is model-complete for the Lean
statement, so an UNSAT answer means no such circuit exists and a SAT answer always comes with a
witness that is re-evaluated on all 64 assignments and re-checked against Lean's size, fan-in,
reads-back, depth and NOT-count definitions before the .lean file is written.

Run: `python3 solve.py <row.json> <out_dir>`; env OPT_T (SAT seconds, 120), OPT_CGP_T (CGP
fast-path seconds, 2), OPT_SOLVER (cadical|kissat), OPT_RELAX_T (probe the one-step relaxation
after an UNSAT, 0). Prints `OK <path> k=0`; exit 2 = statement shape not handled, 3 = no circuit.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
raise SystemExit(subprocess.run([sys.executable, os.path.join(HERE, "vendor", "optgen.py"), *sys.argv[1:]]).returncode)
