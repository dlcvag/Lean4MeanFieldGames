/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: finite speed of propagation

Targets from `PDEBase.HamiltonJacobi.FiniteSpeed`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Finite speed of propagation** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
Theorem 1.39, label `thm: finite speed of propagation`, `chapter1-HJ.tex`, lines 1951–1959;
proof lines 2059–2062):

Let `C > 0` and `R > 0`, and suppose `H₀` satisfies the two Lipschitz conditions
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`.
Let `u` and `v` be bounded and uniformly continuous on `[0, R / C] × ℝ^d`, respectively a
viscosity subsolution and a viscosity supersolution of `∂_t u + H₀(D_x u, x) = 0` on
`(0, R / C) × ℝ^d`. If `u(0, x) ≤ v(0, x)` for all `x ∈ B(0, R)`, then `u(t, x) ≤ v(t, x)` for
all `t ∈ [0, R / C]` and all `x ∈ B(0, R - C t)`.

Follows Tran's proof directly from `viscositySubsolution_sub_of_sub_sup` (Lemma 1.40) and
`viscositySubsolution_nonpos_in_cone` (Lemma 1.41) applied to `w = u - v`. -/
theorem finite_speed_of_propagation {d : ℕ}
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 (R / C) ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 (R / C) ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 (R / C)) (fun _ x p => H₀ p x) v)
    (hinit : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, u (0, x) ≤ v (0, x)) :
    ∀ t ∈ Set.Icc 0 (R / C),
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - C * t), u (t, x) ≤ v (t, x) := by
  sorry

end PDEBase.HamiltonJacobi

end
