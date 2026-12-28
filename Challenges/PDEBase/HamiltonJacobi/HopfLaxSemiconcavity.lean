/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.HopfLax

/-!
# Challenge: Semiconcavity of the Hopf–Lax function

Targets for `PDEBase.HamiltonJacobi.HopfLaxSemiconcavity` (Evans, §3.3.3, Lemmas 3 and 4): the
Hopf–Lax function is semiconcave when the initial datum is, and for uniformly convex
Hamiltonians.
-/

namespace PDEBase.HamiltonJacobi

open Set Filter Topology Metric

/-- **Evans §3.3.3, Lemma 3 (Semiconcavity, p. 129).** If `L : ℝⁿ → ℝ` is convex and superlinear,
`g : ℝⁿ → ℝ` is Lipschitz continuous, and `g(x + z) - 2 g(x) + g(x - z) ≤ C ‖z‖²` for all
`x, z ∈ ℝⁿ`, then the Hopf–Lax function `u = hopfLax L g` satisfies
`u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ C ‖z‖²` for all `x, z ∈ ℝⁿ` and `t > 0`.

Compared to the book's wording, the standing §3.3.2 hypotheses on `L` and `g` are stated explicitly
so that the `iInf` defining `hopfLax` is bounded below (without Lipschitz growth control on `g`,
e.g. `g(x) = -‖x‖²` with `L(q) = ‖q‖² / 2`, `C = -2`, and `t = 1`, the infimum is `-∞` and Lean's
junk `sInf` value `0` violates the inequality), and `min_y` is replaced by `⨅ y` via
`ε`-approximate minimizers. -/
theorem hopfLax_semiconcave_of_initial {n : ℕ}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {C : ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hLs : Superlinear L) (hg : LipschitzWith K g)
    (hg_sc : ∀ x z : EuclideanSpace ℝ (Fin n), g (x + z) - 2 * g x + g (x - z) ≤ C * ‖z‖ ^ 2)
    {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin n)) :
    hopfLax L g (x + z) t - 2 * hopfLax L g x t + hopfLax L g (x - z) t ≤ C * ‖z‖ ^ 2 := by
  sorry

/-- **Evans §3.3.3, Lemma 4 (Semiconcavity again, p. 130).** If `H : ℝⁿ → ℝ` is `C²` and uniformly
convex with constant `θ > 0` (`θ ‖ξ‖² ≤ D²H(p)(ξ, ξ)` for all `p, ξ ∈ ℝⁿ`), `L = H*` is the
Legendre transform `L(q) = sup_p { ⟪p, q⟫ - H(p) }`, and `g : ℝⁿ → ℝ` is Lipschitz continuous,
then the Hopf–Lax function `u = hopfLax L g` satisfies
`u(x + z, t) - 2 u(x, t) + u(x - z, t) ≤ (1 / (θ t)) ‖z‖²` for all `x, z ∈ ℝⁿ` and `t > 0`.

Compared to the book's wording, the Hessian quadratic form `∑_{i,j} H_{p_i p_j}(p) ξ_i ξ_j` in
(35) is written coordinate-freely as `fderiv ℝ (fderiv ℝ H) p ξ ξ` (equal by bilinearity on
`EuclideanSpace ℝ (Fin n)`), convexity and superlinearity of `H` and `L` are deduced from `C²`
uniform convexity rather than assumed separately, and `min_y` in (21) is replaced by `⨅ y`. -/
theorem hopfLax_semiconcave_of_uniformConvex {n : ℕ}
    {H L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} {θ : ℝ}
    (hH_smooth : ContDiff ℝ 2 H) (hθ : 0 < θ)
    (hH_uconv : ∀ p ξ : EuclideanSpace ℝ (Fin n),
      θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ)
    (hL : ∀ q : EuclideanSpace ℝ (Fin n),
      L q = ⨆ p : EuclideanSpace ℝ (Fin n), inner ℝ p q - H p)
    (hg : LipschitzWith K g)
    {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin n)) :
    hopfLax L g (x + z) t - 2 * hopfLax L g x t + hopfLax L g (x - z) t ≤
      1 / (θ * t) * ‖z‖ ^ 2 := by
  sorry

end PDEBase.HamiltonJacobi
