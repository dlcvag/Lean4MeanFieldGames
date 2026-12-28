/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Hyperbolic.ConservationLaw

/-!
# Challenge: Riemann's problem for uniformly convex scalar conservation laws

Targets from `PDEBase.Hyperbolic.RiemannProblem`: the properties of the inverse flux derivative, and
the shock and rarefaction solutions of Evans, §3.4.4, Theorem 4, without its uniqueness clause.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace PDEBase.Hyperbolic

/-- **Characterization of the inverse flux derivative `G = (F')⁻¹`**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.2, equation (28), printed p. 144, and
§3.4.4, printed p. 153).

If `F : ℝ → ℝ` is `C²` and uniformly convex with `deriv (deriv F) z ≥ θ > 0` for all `z`, then
`fluxDerivInv F` is a global two-sided inverse to `deriv F`, is strictly increasing, belongs to
`C¹(ℝ)`, and satisfies the global `(1 / θ)`-Lipschitz bound
`fluxDerivInv F y₂ - fluxDerivInv F y₁ ≤ (y₂ - y₁) / θ` for all `y₁ ≤ y₂`. -/
theorem fluxDerivInv_spec {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z) :
    Function.LeftInverse (fluxDerivInv F) (deriv F) ∧
      Function.RightInverse (fluxDerivInv F) (deriv F) ∧
      StrictMono (fluxDerivInv F) ∧
      ContDiff ℝ 1 (fluxDerivInv F) ∧
      ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → fluxDerivInv F y₂ - fluxDerivInv F y₁ ≤ (y₂ - y₁) / θ := by
  sorry

/-- **Solution of Riemann's problem, shock wave case (`u_l > u_r`)**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, Theorem 4 (i), printed pp. 153–154,
without its uniqueness clause).

Suppose `F : ℝ → ℝ` is `C²` and uniformly convex (`∀ z, θ ≤ deriv (deriv F) z` with `0 < θ`) and
`u_r < u_l`. Then the shock wave `riemannShock F u_l u_r` with speed
`σ = (F u_l - F u_r) / (u_l - u_r)` is an integral solution of `u_t + F(u)_x = 0` with initial
datum `riemannInit u_l u_r`, satisfies the one-sided jump entropy condition
`SatisfiesEntropyCondition (riemannShock F u_l u_r)` (in fact `u(x + z, t) - u(x, t) ≤ 0` for all
`t > 0, z > 0`), and satisfies Lax's shock entropy inequalities `F'(u_r) < σ < F'(u_l)` (§3.4.1,
equation (17), printed p. 142, verified in Step 1 of the proof on printed p. 154).

Uniqueness in Evans's Theorem 4 (i) invokes §3.4.3 Theorem 3, which is not yet in the library,
and is therefore omitted here. -/
theorem riemann_problem_shock {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    {u_l u_r : ℝ} (hu : u_r < u_l) :
    IsIntegralSolution F (riemannInit u_l u_r) (riemannShock F u_l u_r) ∧
      SatisfiesEntropyCondition (riemannShock F u_l u_r) ∧
      (deriv F u_r < (F u_l - F u_r) / (u_l - u_r) ∧
        (F u_l - F u_r) / (u_l - u_r) < deriv F u_l) := by
  sorry

/-- **Solution of Riemann's problem, rarefaction wave case (`u_l < u_r`)**
(Evans, *Partial Differential Equations*, 2nd ed., §3.4.4, Theorem 4 (ii), printed pp. 154–155,
without its uniqueness clause).

Suppose `F : ℝ → ℝ` is `C²` and uniformly convex (`∀ z, θ ≤ deriv (deriv F) z` with `0 < θ`) and
`u_l < u_r`. Then the rarefaction wave `riemannRarefaction F u_l u_r` is an integral solution of
`u_t + F(u)_x = 0` with initial datum `riemannInit u_l u_r`, satisfies the entropy condition
`SatisfiesEntropyCondition (riemannRarefaction F u_l u_r)`, is continuous on `ℝ × (0, ∞)`, and
satisfies the explicit Oleinik one-sided Lipschitz estimate
`riemannRarefaction F u_l u_r (x + z) t - riemannRarefaction F u_l u_r x t ≤ (1 / θ) / t * z`
for all `x ∈ ℝ`, `t > 0`, and `z > 0`.

Uniqueness in Evans's Theorem 4 (ii) invokes §3.4.3 Theorem 3, which is not yet in the library,
and is therefore omitted here. -/
theorem riemann_problem_rarefaction {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {θ : ℝ} (hθ : 0 < θ) (hF'' : ∀ z : ℝ, θ ≤ deriv (deriv F) z)
    {u_l u_r : ℝ} (hu : u_l < u_r) :
    IsIntegralSolution F (riemannInit u_l u_r) (riemannRarefaction F u_l u_r) ∧
      SatisfiesEntropyCondition (riemannRarefaction F u_l u_r) ∧
      ContinuousOn (fun p : ℝ × ℝ => riemannRarefaction F u_l u_r p.1 p.2)
        {p : ℝ × ℝ | 0 < p.2} ∧
      (∀ x t z : ℝ, 0 < t → 0 < z →
        riemannRarefaction F u_l u_r (x + z) t - riemannRarefaction F u_l u_r x t ≤
          (1 / θ) / t * z) := by
  sorry

end PDEBase.Hyperbolic
