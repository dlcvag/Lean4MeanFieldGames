/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LaxOleinikSemigroup
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: space–time Lipschitz bound and uniqueness for the Lax–Oleinik semigroup

Targets from `PDEBase.Control.LaxOleinikLipschitz`, for the regularity and uniqueness used with the
Lax–Oleinik semigroup of Definition 7.3 (`chapter-weakkam.tex`, line 176, and the proof of Theorem
6.11, `chapter-convextorus.tex`, line 670). Each statement is the proved one, with `sorry` for its
proof.
-/

set_option autoImplicit false

open Set
open scoped NNReal

noncomputable section

namespace PDEBase.Control

/-- **Space–time Lipschitz regularity of `laxOleinikSemigroup L t u₀`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, line 176, and
`chapter-convextorus.tex`, line 670): under `IsPeriodicTonelli L θ`, if `u₀` is Lipschitz and
`ℤⁿ`-periodic, then `(t, x) ↦ laxOleinikSemigroup L t u₀ x` is globally Lipschitz in space and
time on `[0, ∞) × ℝⁿ`. -/
theorem laxOleinikSemigroup_lipschitz {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {K₀ : NNReal}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀) :
    ∃ Λ K : ℝ, 0 ≤ Λ ∧ 0 ≤ K ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        |laxOleinikSemigroup L t u₀ x - laxOleinikSemigroup L s u₀ y| ≤
          Λ * ‖x - y‖ + K * |t - s| := by
  sorry

/-- **Uniqueness of the Cauchy solution given by `laxOleinikSemigroup`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, line 176, and
`chapter-convextorus.tex`, line 670): under `IsPeriodicTonelli L θ`, for Lipschitz
`ℤⁿ`-periodic initial data `u₀`, any viscosity solution `w` of
`∂_t w + hamOfTonelli L x (Dw) = 0` that is Lipschitz in space and time on `[0, ∞) × ℝⁿ` and
equals `u₀` at `t = 0` coincides with `(t, x) ↦ laxOleinikSemigroup L t u₀ x` for all `t ≥ 0`. -/
theorem laxOleinikSemigroup_unique_of_lipschitz {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {K₀ : NNReal}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_lip : LipschitzWith K₀ u₀) (hu₀_per : AnalysisBase.Domains.IsPeriodic u₀)
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : ∃ Λ K : ℝ, 0 ≤ Λ ∧ 0 ≤ K ∧
      ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n),
        |w (t, x) - w (s, y)| ≤ Λ * ‖x - y‖ + K * |t - s|)
    (hw_sol : ∀ T : ℝ, 0 < T →
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
        (fun _ x D => hamOfTonelli L x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D)) w)
    (hw_init : ∀ x, w (0, x) = u₀ x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
      w (t, x) = laxOleinikSemigroup L t u₀ x := by
  sorry

end PDEBase.Control

end
