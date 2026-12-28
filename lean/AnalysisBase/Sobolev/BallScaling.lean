/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Scaling from the unit ball to a ball of radius `r`

For `x : ℝ^(n+1)` and `r > 0` let `Φ y = x + r • y`, a homeomorphism taking the unit ball onto
`B(x, r)`. This file records how `Φ` changes volumes, `L^q` norms and averages. It is the scaling
step used for Evans–Gariepy Theorem 4.9.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace AnalysisBase.Sobolev

noncomputable section

/-- The homeomorphism `y ↦ x + r y`. -/
def scaleHomeo {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x)

theorem scaleHomeo_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : scaleHomeo x hr y = x + r • y := rfl

variable {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ} (hr : 0 < r)

theorem scaleHomeo_preimage_ball : scaleHomeo x hr ⁻¹' ball x r = ball 0 1 := by
  ext y
  simp only [mem_preimage, mem_ball, scaleHomeo_apply, dist_eq_norm, add_sub_cancel_left,
    sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h; by_contra h'; push_neg at h'; nlinarith [norm_nonneg y]
  · intro h; nlinarith [norm_nonneg y]

theorem map_scaleHomeo :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map (scaleHomeo x hr) =
      ENNReal.ofReal (r ^ (n + 1))⁻¹ • volume := by
  have h1 : (scaleHomeo x hr : EuclideanSpace ℝ (Fin (n + 1)) → _) =
      (fun y => x + y) ∘ (fun y => r • y) := rfl
  rw [h1, ← Measure.map_map (measurable_const_add x) (measurable_const_smul r)]
  rw [Measure.map_addHaar_smul volume hr.ne']
  rw [Measure.map_smul, map_add_left_eq_self]
  simp [finrank_euclideanSpace, abs_of_pos (pow_pos hr _)]
  exact (measurable_const_add x).aemeasurable

theorem restrict_map_scaleHomeo :
    ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (ball 0 1)).map
        (scaleHomeo x hr) =
      ENNReal.ofReal (r ^ (n + 1))⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (ball x r) := by
  have hemb := (scaleHomeo x hr).measurableEmbedding
  rw [← scaleHomeo_preimage_ball x hr, ← hemb.restrict_map, map_scaleHomeo, Measure.restrict_smul]

/-- The `L^q` norm on a ball scales as `r^{(n+1)/q}`. -/
theorem eLpNorm_comp_scaleHomeo {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hf : AEStronglyMeasurable f ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      (ball x r))) :
    eLpNorm (f ∘ scaleHomeo x hr) q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (ball 0 1)) =
      ENNReal.ofReal (r ^ (n + 1))⁻¹ ^ (1 / q).toReal •
        eLpNorm f q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (ball x r)) := by
  rw [← (scaleHomeo x hr).measurableEmbedding.eLpNorm_map_measure, restrict_map_scaleHomeo]
  exact eLpNorm_smul_measure_of_ne_top hq f _ hf

theorem volume_real_ball_scale (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball x r) =
      r ^ (n + 1) * (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg hr.le _)]

/-- The average over a ball is invariant under the change of variables. -/
theorem setAverage_comp_scaleHomeo (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ⨍ y in ball 0 1, f (scaleHomeo x hr y) = ⨍ z in ball x r, f z := by
  have hint : ∫ y in ball 0 1, f (scaleHomeo x hr y) =
      (r ^ (n + 1))⁻¹ * ∫ z in ball x r, f z := by
    rw [← (scaleHomeo x hr).measurableEmbedding.integral_map (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin (n + 1)))).restrict (ball 0 1)) (g := f),
      restrict_map_scaleHomeo, integral_smul_measure, ENNReal.toReal_ofReal
        (inv_nonneg.2 (pow_nonneg hr.le _)), smul_eq_mul]
  rw [setAverage_eq, setAverage_eq, hint, volume_real_ball_scale x hr]
  have hpos : 0 < (r ^ (n + 1)) := pow_pos hr _
  simp only [smul_eq_mul]
  rw [mul_inv, mul_assoc, mul_comm]
  ring

end

end AnalysisBase.Sobolev
