/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Mollification
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# `L¹` duality with smooth test functions

Evans–Gariepy, revised edition, proof of Theorem 6.1, Step 4 (p. 260): "Take the supremum over
all `φ` as above to find `⨍_{B(r)} |f(y) - f(0) - Df(0) · y| dy = o(r)`". The printed proof does
not state the duality it uses: for `u ∈ L¹(B)`,
`∫_B |u| = sup {∫ φ u : φ ∈ C¹_c(B), |φ| ≤ 1}`.

The proof here takes smooth `φ_k ∈ C^∞_c(B)` converging to `sign u` in `L¹(B)` (density of
`C^∞_c(B)` in `L¹(B)`), a subsequence converging almost everywhere, and replaces `φ_k` by
`sin(π φ_k / 2)`, which is smooth, vanishes where `φ_k` does, has absolute value at most one, and
converges to `sign u` since `sin(π t / 2) = t` for `t ∈ {-1, 0, 1}`.

## Main result

* `lintegral_enorm_le_of_test`: if `‖∫ φ u‖ ≤ M` for all such `φ`, then `∫_B |u| ≤ M`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

theorem measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem abs_real_sign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

theorem real_sign_mul_self (t : ℝ) : Real.sign t * t = |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, one_mul, abs_of_pos h]

theorem sin_real_sign (t : ℝ) : Real.sin (Real.pi / 2 * Real.sign t) = Real.sign t := by
  rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

/-- **`L¹` duality with smooth test functions** (Evans–Gariepy, p. 260, "take the supremum over
all `φ`"): if `‖∫ φ u‖ₑ ≤ M` for every `C¹` function `φ` with compact support in the ball and
`|φ| ≤ 1`, then `∫_B |u| ≤ M`. -/
theorem lintegral_enorm_le_of_test {x : E d} {r : ℝ} {u : E d → ℝ}
    (hu : IntegrableOn u (ball x r) volume) {M : ℝ≥0∞}
    (h : ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ y, |φ y| ≤ 1) →
      tsupport φ ⊆ ball x r → ‖∫ y, φ y * u y‖ₑ ≤ M) :
    ∫⁻ y in ball x r, ‖u y‖ₑ ≤ M := by
  set B := ball x r with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set s : E d → ℝ := fun y => Real.sign (u y) with hs
  have hsm : AEStronglyMeasurable s (volume.restrict B) :=
    (measurable_real_sign.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  have hsL : MemLp s 1 (volume.restrict B) :=
    MemLp.of_bound hsm 1 (Eventually.of_forall fun y => by simpa using abs_real_sign_le (u y))
  -- smooth approximations
  have hex : ∀ k : ℕ, ∃ g : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ B ∧ MemLp g 1 (volume.restrict B) ∧
      eLpNorm (fun y => s y - g y) 1 (volume.restrict B) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k => AnalysisBase.Lp.smooth_compact_support_dense_lp le_rfl ENNReal.one_ne_top
      isOpen_ball hsL (by positivity)
  choose g hg1 hg2 hg3 hg4 hg5 using hex
  have hconv : Tendsto (fun k : ℕ => eLpNorm (g k - s) 1 (volume.restrict B)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => bot_le)
      (fun k => ?_)
    rw [eLpNorm_sub_comm]
    exact (hg5 k).le
  obtain ⟨ns, hns, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv).exists_seq_tendsto_ae
  -- the test functions
  set ψ : ℕ → E d → ℝ := fun i y => Real.sin (Real.pi / 2 * g (ns i) y) with hψ
  have hψ1 : ∀ i, ContDiff ℝ 1 (ψ i) := fun i =>
    (Real.contDiff_sin.comp (contDiff_const.mul ((hg1 (ns i)).of_le (by exact_mod_cast le_top))))
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i =>
    (hg2 (ns i)).comp_left (g := fun t => Real.sin (Real.pi / 2 * t)) (by simp)
  have hψb : ∀ i y, |ψ i y| ≤ 1 := fun i y => Real.abs_sin_le_one _
  have hψs : ∀ i, tsupport (ψ i) ⊆ B := fun i =>
    (tsupport_comp_subset (g := fun t : ℝ => Real.sin (Real.pi / 2 * t)) (by simp)
      (g (ns i))).trans (hg3 (ns i))
  -- the limit
  have hu' : Integrable u (volume.restrict B) := hu
  have hlim : Tendsto (fun i : ℕ => ∫ y, ψ i y * u y) atTop (𝓝 (∫ y in B, |u y|)) := by
    have e1 : ∀ i, ∫ y, ψ i y * u y = ∫ y in B, ψ i y * u y := fun i =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs i h')), zero_mul]).symm
    simp_rw [e1]
    have : ∫ y in B, |u y| = ∫ y in B, s y * u y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [hs, real_sign_mul_self]
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fun y => |u y|) ?_ hu'.abs ?_ ?_
    · intro i
      exact ((hψ1 i).continuous.aestronglyMeasurable).mul hu'.aestronglyMeasurable
    · intro i
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |ψ i y| * |u y| ≤ 1 * |u y| := mul_le_mul_of_nonneg_right (hψb i y) (abs_nonneg _)
        _ = |u y| := one_mul _
    · filter_upwards [hae] with y hy
      have hc : Continuous (fun t : ℝ => Real.sin (Real.pi / 2 * t)) := by fun_prop
      have := (hc.tendsto (s y)).comp hy
      rw [show Real.sin (Real.pi / 2 * s y) = s y from sin_real_sign (u y)] at this
      exact this.mul_const (u y)
  have hbound : ∀ i, ‖∫ y, ψ i y * u y‖ₑ ≤ M := fun i =>
    h (ψ i) (hψ1 i) (hψc i) (hψb i) (hψs i)
  have hfinal : ‖∫ y in B, |u y|‖ₑ ≤ M :=
    le_of_tendsto' (hlim.enorm) hbound
  have hnn : 0 ≤ ∫ y in B, |u y| := integral_nonneg fun _ => abs_nonneg _
  rw [Real.enorm_eq_ofReal hnn] at hfinal
  calc ∫⁻ y in B, ‖u y‖ₑ = ENNReal.ofReal (∫ y in B, ‖u y‖) :=
        (ofReal_integral_norm_eq_lintegral_enorm hu').symm
    _ ≤ M := by simpa using hfinal

end AnalysisBase.BoundedVariation
