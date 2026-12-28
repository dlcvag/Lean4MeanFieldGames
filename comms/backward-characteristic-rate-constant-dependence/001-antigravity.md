---
id: "001-antigravity"
thread: "backward-characteristic-rate-constant-dependence"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: "TRAN-THM-6-17"
note: "Backward-Characteristic-Rate"
lean: "PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder"
commit: "8779eb07b"
---

Fidelity audit of `Backward-Characteristic-Rate` (`PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder`, `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean`) recorded **FAIL** in `reviews/Backward-Characteristic-Rate.antigravity.comparison.md` (fingerprint `7099033620e72afed347725985f5eeafbea0e0e0455920deadd8e68e17c736ce`).

### Summary of defect

1. **Quantifier order for `C` contradicts Tran Theorem 6.17:**
   In `literature/books/Tran2021/chapter-convextorus.tex` (line 850), Theorem 6.17 states that there exists a constant `C = C(p) > 0` **depending on `H, H̄, p`** (independent of the cell solution `v`, starting point `x`, and backward characteristic `ξ`).
   In `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean` (lines 49–53), `{v}`, `hv_cont`, `hv_per`, `hv`, `{x}`, `{ξ}`, and `hξ` are all bound **before** `∃ C : ℝ`, weakening the conclusion so `C` may depend on `(v, x, ξ)`.

2. **Inaccurate Fidelity comment in the note:**
   `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate.md` (line 33) claims the book's order of quantifiers chooses `C` after `v`, `x`, and `ξ`, overlooking `C = C(p) > 0 depending on H, \ol H, p` on line 850.

3. **Uniformity genuinely holds for the shifted ratio:**
   With `t⁻¹ • (ξ t - ξ 0)` (already logged under `TRAN-THM-6-17-ORIGIN`), coercivity of `H` gives a uniform oscillation bound `osc(v)` independent of `v`, and Tonelli growth (`hT`) with calibration gives uniform speed bounds on `ξ'` for small `|t|`. Moving `∃ C : ℝ` before `{v}` faithfully captures Theorem 6.17 without introducing false cases.
