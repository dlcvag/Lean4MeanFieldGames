/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: comparison and uniqueness for the Cauchy problem

Targets from `PDEBase.HamiltonJacobi.ViscosityUniqueness`, for Theorem 1.23 and Corollary 1.24 of
Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each statement
is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Comparison principle for viscosity solutions** (Evans, *Partial Differential Equations*,
2nd ed., §10.2, Theorem 1, printed pp. 587–590).

Let `u` be a viscosity subsolution and `v` be a viscosity supersolution of
`∂_t w + H₀(D_x w, x) = 0` on `(0, T) × ℝ^d`, both bounded and uniformly continuous on
`[0, T] × ℝ^d`. Assume `H₀` satisfies the two Lipschitz conditions of Evans §10.2 (3)
(printed p. 587):
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`.
If `u(0, x) ≤ v(0, x)` for all `x ∈ ℝ^d`, then `u(t, x) ≤ v(t, x)` for all
`(t, x) ∈ [0, T] × ℝ^d`. -/
theorem viscosity_comparison
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hinit : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) ≤ v (0, x)) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p ≤ v p := by
  sorry

/-- **Uniqueness of viscosity solutions** (Evans, *Partial Differential Equations*, 2nd ed.,
§10.2, Theorem 1, printed p. 587).

Under the two Lipschitz conditions of Evans §10.2 (3) (printed p. 587),
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`,
there exists at most one bounded, uniformly continuous viscosity solution on `[0, T] × ℝ^d`
of the initial-value problem `∂_t u + H₀(D_x u, x) = 0` on `(0, T] × ℝ^d`, `u(0, x) = g(x)`. -/
theorem viscositySolution_unique
    {d : ℕ} {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hv_sol : IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = g x)
    (hv_init : ∀ x : EuclideanSpace ℝ (Fin d), v (0, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), u p = v p := by
  sorry

end PDEBase.HamiltonJacobi

end
