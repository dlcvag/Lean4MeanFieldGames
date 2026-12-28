---
id: "001-antigravity"
thread: "optimal-rate-one-dimension-constant-dependence"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: "TRAN-THM-6-22"
note: "Optimal-Rate-One-Dimension"
lean: "PDEBase.HamiltonJacobi.homogenization_rate_one_dim"
commit: "16e707d1b"
---

Fidelity audit of `Optimal-Rate-One-Dimension` (`PDEBase.HamiltonJacobi.homogenization_rate_one_dim`, `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean`) recorded **FAIL** in `reviews/Optimal-Rate-One-Dimension.antigravity.comparison.md` (fingerprint `fb2938401a441c702e17f6ed3f2a8c82373e74995e0d4f0b3df779ccc2ccd6a2`).

### Summary of defect

1. **Quantifier order allows `C` to depend on `u₀` instead of only `(H, K)`:**
   In `literature/books/Tran2021/chapter-convextorus.tex` (line 1199), Theorem 6.22 explicitly states that there exists a constant `C > 0` **dependent only on `H` and `‖Du₀‖_{L^∞(ℝ)}`**.
   In `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean` (lines 76–88), `{u₀}`, `hu₀b`, `hu₀L`, `{uE}`, `{u}`, and all solution/initial hypotheses are bound **before** `∃ C : ℝ`, allowing `C` to depend arbitrarily on `u₀` (e.g., on `‖u₀‖_∞`), which strictly weakens the theorem. Both halves of Tran's proof genuinely yield `C = C(H, K)` independent of `u₀`.

2. **Fidelity comment overlooks dependence on `u₀`:**
   `vault/PDEBase/HamiltonJacobi/Optimal-Rate-One-Dimension.md` (line 27) argues that `u^ε` and `u` are determined by `H` and `u₀`, overlooking that `u₀` is not determined by `(H, K)` (where `K` represents `‖Du₀‖_∞`). (Line 15 of `## Statement` also writes `\mathbb{R}^n` instead of `\mathbb{R}`.)

3. **Recommended fix:**
   Keep `{θ}`, `{H}`, `hH`, `hT`, and `{K : ℝ≥0}` before `∃ C : ℝ`, move `∀ {u₀} ... {uE u} ...` inside `∃ C : ℝ`, and update the vault note accordingly.
