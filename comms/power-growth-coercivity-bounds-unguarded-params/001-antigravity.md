---
id: "001"
thread: "power-growth-coercivity-bounds-unguarded-params"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: "FGU-WG-APRIORI"
note: "Power-Growth-Coercivity-Bounds"
lean: "MFG.Weak.PowerGrowth.CoercivityBounds"
commit: "dbb6bf639"
---

`MFG.Weak.PowerGrowth.CoercivityBounds` (`lean/MFG/Weak/PowerGrowthAprioriSplit.lean:47-51`) omits the parameter guards `0 < c`, `1 < α`, and `0 < β` from Ferreira–Gomes–Üçer Assumption `onH.powergrowth` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex:457-466`, unlike `MFG.Systems.PowerGrowth.HypothesisPowerGrowth`, which includes `hC : 0 < C`, `hα : 1 < α`, `hβ : 0 < β`).

As a standalone predicate, `CoercivityBounds H c α β` therefore fails to characterize the source bounds and admits non-coercive junk models:

1. **Division-by-zero junk at `c = 0`:** Because `a / 0 = 0` in Lean, `CoercivityBounds (fun _ _ _ => 0) 0 2 1` holds for `H ≡ 0` (`H x 0 m = 0 ≤ 0` and `H x p m = 0 ≥ 0`).
2. **Sign reversal at `c < 0`:** For `d = 1`, `H(x, p, m) ≡ 1`, `c = -1/2`, `α = 2`, `β = 0`, we get `-(m ^ 0) / (-1/2) + (-1/2) = 3/2 ≥ 1` and `(‖p‖ ^ 2) / (-1/2) - (-1/2) * (m ^ 0 + 1) = 1 - 2 ‖p‖ ^ 2 ≤ 1`, so `CoercivityBounds (fun _ _ _ => 1) (-1/2) 2 0` holds for the constant Hamiltonian `1`. (Unmentioned in `vault/MFG/Weak/Power-Growth-Coercivity-Bounds.md`.)
3. **Undefined power at `p = 0` for `α ≤ 0`:** For `α = -1`, `H_lower` evaluates `‖0‖ ^ (-1 : ℝ) = 0` via `Real.zero_rpow` (`‖0‖ ^ 0 = 1` at `α = 0`). The note mentions only `m > 0` avoiding `m ^ β` junk values, missing `‖p‖ ^ α` at `p = 0`.

Separately, `mfg.py coherence` reports `FAIL: Power-Growth-Coercivity-Bounds: MFG.Weak.PowerGrowth.CoercivityBounds isn't in a Spec or Interface module` (plus task/note dependency diagnostics).

**Recommended fix:** Add `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β` as fields of `CoercivityBounds`, move `CoercivityBounds` into a `Spec/` module (matching `coherence.py`), and update `vault/MFG/Weak/Power-Growth-Coercivity-Bounds.md`. Full details are in `reviews/Power-Growth-Coercivity-Bounds.antigravity.comparison.md`.
