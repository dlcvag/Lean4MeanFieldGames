/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.Spec.HamiltonJacobi.Perron

/-!
# Challenge: Perron's method for the Cauchy problem

Targets from `PDEBase.HamiltonJacobi.PerronCauchy`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Perron's method for the Cauchy problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.34, label `Perron method for Cauchy problem`, `chapter1-HJ.tex`,
lines 1701–1714; proof lines 1727–1772):

Let `H : ℝ^d → (ℝ^d →L[ℝ] ℝ) → ℝ` be continuous, `u₀ ∈ C¹(ℝ^d)`, and `C₀ ≥ 0` with
`|H(x, Du₀(x))| ≤ C₀` for all `x ∈ ℝ^d`. Assuming the Perron supremum `u = perronSupremum H u₀ C₀`
is continuous on `(0, ∞) × ℝ^d` (an explicit hypothesis reflecting line 1728 of Tran's proof,
omitted in the printed theorem statement), `u` is a viscosity solution of
`∂_t u + H(x, D_x u) = 0` on `(0, ∞) × ℝ^d` and satisfies
`u₀(x) - C₀ t ≤ u(t, x) ≤ u₀(x) + C₀ t` on `(0, ∞) × ℝ^d`. -/
theorem perronSupremum_isViscositySolution {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H x (fderiv ℝ u₀ x)| ≤ C₀)
    (hu_cont : ContinuousOn (perronSupremum H u₀ C₀) (Set.Ioi 0 ×ˢ Set.univ)) :
    IsViscositySolution (Set.Ioi 0) (fun _ x p => H x p) (perronSupremum H u₀ C₀) ∧
      (∀ z ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        u₀ z.2 - C₀ * z.1 ≤ perronSupremum H u₀ C₀ z ∧
          perronSupremum H u₀ C₀ z ≤ u₀ z.2 + C₀ * z.1) := by
  sorry

end PDEBase.HamiltonJacobi

end
