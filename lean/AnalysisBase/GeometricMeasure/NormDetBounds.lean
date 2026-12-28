/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.GeometricMeasure.LipschitzHausdorff
import AnalysisBase.Lp.LinearJacobian

/-!
# Bounds for the Jacobian of a linear map

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), proof of
Lemma 3.3 (p. 118): if a linear map `M` between Euclidean spaces satisfies
`c |v| ≤ |M v| ≤ C |v|` then `cⁿ ≤ J M ≤ Cⁿ`, where `J M = LinearMap.normDet M`.

The book writes `M = O ∘ S` and compares `|det S|` with the volume of the image of a ball. Here the
Jacobian is compared with the Euclidean Hausdorff measure of the image of the unit ball, which is
`normDet M` times its volume (`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`),
and Lipschitz maps change `μHE[n]` by at most the `n`-th power of their constant. This is the same
volume comparison, with no polar decomposition needed at this step.

We also show that a linear map with positive Jacobian `L` has the form `|L v| = |S v|` for a
symmetric automorphism `S` (the symmetric factor of the polar decomposition), which the cover
(book's step 4) needs.
-/

open MeasureTheory Module Metric
open scoped NNReal ENNReal

namespace AnalysisBase.GeometricMeasure

section NormDet

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem volume_ball_ne (x : U) : volume (ball x 1) ≠ 0 ∧ volume (ball x 1) ≠ ⊤ :=
  ⟨(measure_ball_pos volume x one_pos).ne', measure_ball_lt_top.ne⟩

/-- **Upper bound for the Jacobian.** If `|M v| ≤ c |v|` for all `v`, then `J M ≤ c ^ dim U`. -/
theorem normDet_le_pow_of_norm_le (M : U →ₗ[ℝ] V) {c : ℝ≥0} (hM : ∀ v, ‖M v‖ ≤ c * ‖v‖) :
    M.normDet ≤ (c : ℝ) ^ finrank ℝ U := by
  have hlip : LipschitzOnWith c M (ball (0 : U) 1) :=
    (LipschitzWith.of_dist_le_mul fun x y => by
      simpa [dist_eq_norm, ← map_sub] using hM (x - y)).lipschitzOnWith
  have h1 := M.euclideanHausdorffMeasure_image_eq_normDet_mul_volume (ball (0 : U) 1)
  have h2 := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hlip (finrank ℝ U)
  rw [h1, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h2
  obtain ⟨h0, htop⟩ := volume_ball_ne (0 : U)
  have h3 := (ENNReal.mul_le_mul_iff_left h0 htop).1 h2
  have h4 : ENNReal.ofReal M.normDet ≤ ENNReal.ofReal ((c : ℝ) ^ finrank ℝ U) := by
    rw [ENNReal.ofReal_pow c.coe_nonneg, ENNReal.ofReal_coe_nnreal]; exact_mod_cast h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- **Lower bound for the Jacobian.** If `c |v| ≤ |M v|` for all `v` and `c > 0`, then
`c ^ dim U ≤ J M`. -/
theorem pow_le_normDet_of_le_norm (M : U →ₗ[ℝ] V) {c : ℝ≥0} (hc : 0 < c)
    (hM : ∀ v, c * ‖v‖ ≤ ‖M v‖) : (c : ℝ) ^ finrank ℝ U ≤ M.normDet := by
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have := hM v
    rw [hv, norm_zero] at this
    have : ‖v‖ ≤ 0 := by
      by_contra h
      push Not at h
      exact absurd this (not_le.2 (mul_pos (by exact_mod_cast hc) h))
    exact norm_le_zero_iff.1 this
  have : Nonempty U := ⟨0⟩
  set g : V → U := Function.invFun M with hg
  have hgM : ∀ u, g (M u) = u := Function.leftInverse_invFun hinj
  have hlip : LipschitzOnWith c⁻¹ g (M '' ball (0 : U) 1) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨u, -, rfl⟩ _ ⟨w, -, rfl⟩
    rw [hgM, hgM, dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_inv]
    have := hM (u - w)
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    rw [inv_mul_eq_div, le_div_iff₀ hc']
    linarith
  have himg : g '' (M '' ball (0 : U) 1) = ball 0 1 := by
    rw [Set.image_image]; simp [hgM]
  have h2 := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hlip (finrank ℝ U)
  rw [himg, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    M.euclideanHausdorffMeasure_image_eq_normDet_mul_volume] at h2
  obtain ⟨h0, htop⟩ := volume_ball_ne (0 : U)
  have h3 : (1 : ℝ≥0∞) * (volume : Measure U) (ball (0 : U) 1) ≤
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U * ENNReal.ofReal M.normDet *
        (volume : Measure U) (ball 0 1) := by
    rw [one_mul, mul_assoc]; exact h2
  have h4 := (ENNReal.mul_le_mul_iff_left h0 htop).1 h3
  have h5 : (c : ℝ≥0∞) ^ finrank ℝ U * 1 ≤ (c : ℝ≥0∞) ^ finrank ℝ U *
      (((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U * ENNReal.ofReal M.normDet) := by
    exact mul_le_mul' le_rfl h4
  have h6 : (c : ℝ≥0∞) ^ finrank ℝ U *
      (((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ U * ENNReal.ofReal M.normDet) =
      ENNReal.ofReal M.normDet := by
    rw [← mul_assoc, ← mul_pow, ← ENNReal.coe_mul, mul_inv_cancel₀ hc.ne']
    simp
  rw [h6, mul_one] at h5
  have h7 : ENNReal.ofReal ((c : ℝ) ^ finrank ℝ U) ≤ ENNReal.ofReal M.normDet := by
    rw [ENNReal.ofReal_pow c.coe_nonneg, ENNReal.ofReal_coe_nnreal]; exact_mod_cast h5
  exact (ENNReal.ofReal_le_ofReal_iff M.normDet_nonneg).1 h7

end NormDet

section Polar

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The symmetric factor of the polar decomposition** (book's step 4, `L = O ∘ S`). An injective
linear map `L : E → F`, `dim E ≤ dim F`, has a symmetric injective `S : E → E` with
`|S v| = |L v|` for all `v`. -/
theorem exists_symmetric_injective_norm_eq (L : E →ₗ[ℝ] F) (hdim : finrank ℝ E ≤ finrank ℝ F)
    (hL : Function.Injective L) :
    ∃ S : E →L[ℝ] E, (S : E →ₗ[ℝ] E).IsSymmetric ∧ Function.Injective S ∧
      ∀ v, ‖S v‖ = ‖L v‖ := by
  obtain ⟨S, O, hS, hO, hLO, -⟩ :=
    AnalysisBase.Lp.exists_polar_decomposition_abs_det_sq_of_finrank_le L hdim
  have hnorm : ∀ w, ‖O w‖ = ‖w‖ := by
    intro w
    have h : inner ℝ (O w) (O w) = inner ℝ w w := by
      rw [← LinearMap.adjoint_inner_right]
      have h1 : (LinearMap.adjoint O) (O w) = w := LinearMap.congr_fun hO w
      rw [h1]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have hLv : ∀ v, ‖L v‖ = ‖S v‖ := fun v => by rw [hLO]; exact hnorm _
  refine ⟨LinearMap.toContinuousLinearMap S, hS, ?_, fun v => (hLv v).symm⟩
  intro v w hvw
  apply hL
  have : S v = S w := hvw
  rw [hLO]
  simp [this]

end Polar

end AnalysisBase.GeometricMeasure
