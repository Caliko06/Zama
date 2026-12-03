-- Starter Lean 4 proof template for Zama solver plugins.
-- Checklist (see CONTRIBUTING.md & docs/RULES.md):
--   1. Place all module header lines in one contiguous block at the top.
--   2. Avoid placeholder tactics or unverified external evaluators.
--   3. Scope limit options with `in` (only maxHeartbeats, maxRecDepth, synthInstance.*).
--   4. Keep the final file strictly under 524,288 bytes (512 KiB).

namespace PEqualNP.Outside.__MOD___aux

-- Put reusable kernel-checked decision procedures / certificate checkers here.
-- Your C/C++ search binary only needs to emit compact data tables or DAG nodes.

end PEqualNP.Outside.__MOD___aux

-- Match the exact upstream theorem signature from `row["statement"]` / `row["template"]`.
-- set_option maxHeartbeats 0 in
-- theorem PEqualNP.Outside.__MOD__ : ... := by
--   ...
