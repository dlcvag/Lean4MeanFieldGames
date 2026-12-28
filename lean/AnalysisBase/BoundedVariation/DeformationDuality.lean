/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # `L¹` duality with smooth unit fields

For an integrable vector field `w` on `E d` that vanishes outside `closedBall 0 R`, the integral
`∫ ‖w‖` is the limit of the pairings `∫ ⟪w, ψₙ⟫` for smooth, compactly supported fields `ψₙ`
with `‖ψₙ‖ ≤ 1`, supported in `closedBall 0 (R + 1)`. The fields are mollifications of the unit
field `w / ‖w‖`. This is used in step 3 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`.

* `exists_smooth_dual`: the duality statement.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The `n`th mollifier bump: inner radius `1 / (2 (n + 1))`, outer radius `1 / (n + 1)`. -/
noncomputable def mollBump (d n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    have : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]
    nlinarith⟩

/-- The unit field `w / ‖w‖` (zero where `w` vanishes). -/
noncomputable def unitField (w : E d → E d) (x : E d) : E d := (‖w x‖)⁻¹ • w x

theorem norm_unitField_le (w : E d → E d) (x : E d) : ‖unitField w x‖ ≤ 1 := by
  unfold unitField
  by_cases h : w x = 0
  · simp [h]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem inner_unitField (w : E d → E d) (x : E d) : ⟪w x, unitField w x⟫ = ‖w x‖ := by
  unfold unitField
  by_cases h : w x = 0
  · simp [h]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.2 h
    field_simp

/-- **Duality with smooth unit fields.** If `w` is integrable and vanishes outside
`closedBall 0 R`, there are smooth compactly supported fields `ψₙ` with `‖ψₙ‖ ≤ 1`, vanishing
outside `closedBall 0 (R + 1)`, with `∫ ⟪w, ψₙ⟫ → ∫ ‖w‖`. -/
theorem exists_smooth_dual {w : E d → E d} (hw : Integrable w) {R : ℝ}
    (hw0 : ∀ x, R < ‖x‖ → w x = 0) :
    ∃ ψ : ℕ → E d → E d, (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n x, R + 1 < ‖x‖ → ψ n x = 0) ∧ (∀ n x, ‖ψ n x‖ ≤ 1) ∧
      Tendsto (fun n => ∫ x, ⟪w x, ψ n x⟫) atTop (𝓝 (∫ x, ‖w x‖)) := by
  set g : E d → E d := unitField w with hg
  have hgs : support g ⊆ closedBall 0 R := fun x hx => by
    by_contra h
    exact hx (by simp only [hg, unitField, hw0 x (by simpa using h)]; simp)
  have hgint : Integrable g := by
    rw [← integrableOn_iff_integrable_of_support_subset hgs]
    refine Measure.integrableOn_of_bounded (M := 1) (measure_closedBall_lt_top).ne
      ?_ (ae_of_all _ fun x => norm_unitField_le w x)
    exact ((hw.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable).smul
      hw.aestronglyMeasurable)
  set ρ : ℕ → E d → ℝ := fun n => (mollBump d n).normed volume with hρ
  set ψ : ℕ → E d → E d := fun n => ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hψ
  have hρsupp : ∀ n : ℕ, support (ρ n) = ball 0 (1 / ((n : ℝ) + 1)) := fun n =>
    (mollBump d n).support_normed_eq
  have hψd : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n =>
    (mollBump d n).hasCompactSupport_normed.contDiff_convolution_left _
      (mollBump d n).contDiff_normed hgint.locallyIntegrable
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    (mollBump d n).hasCompactSupport_normed.convolution _
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hgs)
  have hψn : ∀ n x, ‖ψ n x‖ ≤ 1 := fun n x => by
    have hint := (mollBump d n).integrable_normed (μ := volume)
    simp only [hψ, convolution_def]
    calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n t) (g (x - t))‖
        ≤ ∫ t, ρ n t := by
          refine norm_integral_le_of_norm_le hint (ae_of_all _ fun t => ?_)
          simp only [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs]
          rw [abs_of_nonneg ((mollBump d n).nonneg_normed t)]
          calc ρ n t * ‖g (x - t)‖ ≤ ρ n t * 1 :=
                mul_le_mul_of_nonneg_left (norm_unitField_le w _)
                  ((mollBump d n).nonneg_normed t)
            _ = ρ n t := mul_one _
      _ = 1 := (mollBump d n).integral_normed
  have hψ0 : ∀ n x, R + 1 < ‖x‖ → ψ n x = 0 := fun n x hx => by
    by_contra h
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset
      (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) h
    have h1 : ‖a‖ < 1 / ((n : ℝ) + 1) := by
      have := hρsupp n ▸ ha
      simpa using this
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : ‖b‖ ≤ R := by simpa using hgs hb
    have := norm_add_le a b
    linarith
  refine ⟨ψ, hψd, hψc, hψ0, hψn, ?_⟩
  -- almost everywhere convergence of the mollifications
  have hconv : ∀ᵐ x ∂(volume : Measure (E d)), Tendsto (fun n => ψ n x) atTop (𝓝 (g x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
      (φ := fun n => mollBump d n) ?_ ?_ hgint.locallyIntegrable
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => ?_
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      rw [show 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) by field_simp]
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => ⟪w x, ψ n x⟫) volume := fun n =>
    hw.aestronglyMeasurable.inner (hψd n).continuous.aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (fun x => ‖w x‖) hmeas hw.norm
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left (hψn n x) (norm_nonneg (w x))))
    (hconv.mono fun x hx => (tendsto_const_nhds.inner hx))
  simpa only [hg, inner_unitField] using hlim

end AnalysisBase.BoundedVariation
