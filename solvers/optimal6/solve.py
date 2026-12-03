#!/usr/bin/env python3
"""optimal6: "An optimal N-gate circuit [of depth at most D] for six-input table T [with at most K NOT gates]" (wave 6799de2286).
Vendored from pequalnp-auto/pipeline/sol/optgen.py: ra/cgp6_fast (or cgp6_notcap when K is set) over seeds, first circuit
meeting the depth/NOT bound, dead AND gates pad to exactly N, 64-point re-check, King-ty's merged proof shape (#159038).
EXPERIMENTAL, measured 2026-12-03: one depth-5 unit solved (0.85 s, Lean pass); production 0/109 (depth-4 and NOT-bounded
units miss: needs a depth-aware search). Prints `OK <path> k=0`, exit 3 when no circuit is found."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
raise SystemExit(subprocess.run([sys.executable, os.path.join(HERE, "vendor", "optgen.py"), *sys.argv[1:]]).returncode)
