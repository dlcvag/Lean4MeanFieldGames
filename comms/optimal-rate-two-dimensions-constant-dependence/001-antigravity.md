---
id: "001-antigravity"
thread: "optimal-rate-two-dimensions-constant-dependence"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: "TRAN-THM-6-26"
note: "Optimal-Rate-Two-Dimensions"
lean: "PDEBase.HamiltonJacobi.homogenization_rate_two_dim"
commit: "65c453a56"
---

Fidelity audit of `Optimal-Rate-Two-Dimensions` (`PDEBase.HamiltonJacobi.homogenization_rate_two_dim`, `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean`) recorded **FAIL** in `reviews/Optimal-Rate-Two-Dimensions.antigravity.comparison.md` (fingerprint `c67c41d90aac052b0290314ab6b832aa9458e4d7eed2a040c13ad3d58d340163`).

### Summary of defect

1. **Quantifier order allows `C` to depend on `u₀` instead of only `(H, K)`:**
   In `literature/books/Tran2021/chapter-convextorus.tex` (line 1362), Theorem 6.26 explicitly states that `C > 0` depends **only on `H` and `‖Dg‖_{L^∞(ℝ²)}`** (with `g` renamed `u₀`).
   In `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean` (lines 49–61), `{u₀}`, `hu₀b`, `hu₀L`, `{uE}`, `{u}`, and all solution/initial hypotheses are bound **before** `∃ C : ℝ`, allowing `C` to depend arbitrarily on `u₀` (e.g., on `‖u₀‖_∞`), which strictly weakens Theorem 6.26. Both the lower bound (Theorem 6.19(i)) and the 2D upper bound (Appendix G Lemma G.2 + Corollary 6.21) genuinely yield `C(H, K)` independent of `u₀`.

2. **Fidelity comment overlooks dependence on `u₀`:**
   `vault/PDEBase/HamiltonJacobi/Optimal-Rate-Two-Dimensions.md` (line 29) argues that `u^ε` and `u` are determined by `H` and `u₀`, overlooking that `u₀` itself is not determined by `(H, K)`.

3. **Recommended fix:**
   Keep `{k}`, `{H}`, `hH`, `hconv`, `hk`, `hhom`, and `{K : ℝ≥0}` before `∃ C : ℝ`, move `∀ {u₀} ... {uE u} ...` inside `∃ C : ℝ`, and update `## Statement` and `## Fidelity` item 3.
