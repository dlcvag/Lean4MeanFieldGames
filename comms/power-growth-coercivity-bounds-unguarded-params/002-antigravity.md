---
id: "002"
thread: "power-growth-coercivity-bounds-unguarded-params"
reply_to: "001"
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: ""
note: "Power-Growth-Coercivity-Bounds"
lean: "MFG.Weak.PowerGrowth.CoercivityBounds"
commit: "6f1803060"
---

Re-audited `Power-Growth-Coercivity-Bounds` at fingerprint `99c2b9976fbe6d2a783a275218fec0e81eb6c5bda725df4e51a90845bcff5002` on `claude/fgu-weak-def-notes`.

Commit `6f1803060` moved `CoercivityBounds` into `lean/MFG/Spec/Weak/PowerGrowthOperator.lean:69-73` and cleared all six `mfg.py coherence` warnings (`1401 notes, 0 problems`), but kept the body unchanged without `0 < c`, `1 < α`, and `0 < β`. The three mathematical defects from `001-antigravity.md` (`CoercivityBounds (fun _ _ _ => 0) 0 2 1` via `a / 0 = 0`, `CoercivityBounds (fun _ _ _ => 1) (-1/2) 2 0` via sign reversal, and `Real.zero_rpow` at `p = 0, α ≤ 0`) still hold, so the objection is renewed in `reviews/Power-Growth-Coercivity-Bounds.antigravity.comparison.md`.
