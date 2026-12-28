/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Theorem 1.36 from the data, without assumed barriers

Targets from `PDEBase.HamiltonJacobi.CauchyLipschitz` for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: for `C¹` data with bounded values and
derivative, the barriers `u₀ ∓ C₀ t` are derived by comparison, so every bounded uniformly
continuous viscosity solution of the Cauchy problem is Lipschitz, and it is unique. Each statement
is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Barriers for the Cauchy problem, by comparison.** Let `H₀` be Lipschitz as in the comparison
principle and let `u₀` be `C¹` with bounded values and bounded derivative, and put
`C₀ ≥ sup_x |H₀(Du₀(x), x)|`. A bounded uniformly continuous viscosity solution `u` of the Cauchy
problem on every slab with `u(0, ·) = u₀` lies between the classical sub- and supersolutions
`u₀ x - C₀ t` and `u₀ x + C₀ t`. -/
theorem cauchy_barriers_of_comparison
    {d : ℕ} {C C₀ : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀))
    (hu₀_grad : ∃ K : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ K)
    (hH_u₀ : ∀ x : EuclideanSpace ℝ (Fin d), |H₀ (fderiv ℝ u₀ x) x| ≤ C₀)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x) :
    (∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u₀ x - C₀ * t ≤ u (t, x)) ∧
      ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) ≤ u₀ x + C₀ * t := by
  sorry

/-- **Theorem 1.36, a priori part** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1814–1869).

Let `H₀` satisfy the two Lipschitz conditions of the comparison principle, be coercive, and be
bounded where the momentum is bounded (`∀ R, ∃ M, ‖p‖ ≤ R → |H₀ p x| ≤ M` for all `x`, the
boundedness on `ℝⁿ × B(0, R)` of `(con:H-coercive)`). Let `u₀` be `C¹`, bounded, with bounded
derivative. Then every bounded uniformly continuous viscosity solution `u` of the Cauchy problem
`∂_t u + H₀(D_x u, x) = 0`, `u(0, ·) = u₀` (on `(0, T) × ℝ^d` for every `T > 0`) is Lipschitz in
time, with a constant `C₀ ≥ 0` depending only on `u₀` and `H₀`, and Lipschitz in space. The
barriers `u₀ ∓ C₀ t` of the book are not assumed but derived
(`cauchy_barriers_of_comparison`). -/
theorem cauchy_lipschitz_of_bounded_C1_data
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p x, ‖p‖ ≤ R → |H₀ p x| ≤ M)
    (hH₀_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → M ≤ H₀ p x)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : Bornology.IsBounded (Set.range u₀))
    (hu₀_grad : ∃ K : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ K)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = u₀ x) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u (t + s, x) - u (t, x)| ≤ C₀ * s) ∧
        ∃ L : NNReal, ∀ t ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
          |u (t, x) - u (t, y)| ≤ (L : ℝ) * ‖x - y‖ := by
  sorry

/-- **Uniqueness of the bounded uniformly continuous viscosity solution of the Cauchy problem on
`[0, ∞) × ℝ^d`** (Tran, `chapter1-HJ.tex`, lines 1216–1219 and Theorem 1.36): under the two
Lipschitz conditions, two viscosity solutions that are bounded and uniformly continuous on every
slab `[0, T] × ℝ^d` and have the same initial values agree for all `t ≥ 0`. -/
theorem cauchy_unique_of_bounded_uc
    {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (u '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hu_uc : ∀ T > 0, UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) u)
    (hu_init : ∀ x : EuclideanSpace ℝ (Fin d), u (0, x) = g x)
    (hv_bdd : ∀ T > 0, Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : ∀ T > 0, UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H₀ p x) v)
    (hv_init : ∀ x : EuclideanSpace ℝ (Fin d), v (0, x) = g x) :
    ∀ t ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), u (t, x) = v (t, x) := by
  sorry

end PDEBase.HamiltonJacobi

end
