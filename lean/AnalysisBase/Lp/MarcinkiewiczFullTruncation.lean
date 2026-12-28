/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Marcinkiewicz

/-!
# Truncation and distribution estimates for full Marcinkiewicz interpolation

The functions `marcinkiewiczFull_hA` and `marcinkiewiczFull_gA` are the clipped truncations
used in Proposition 6.25 and the proof of Folland's Theorem 6.28. Their distribution functions
are computed without any assumption on the measure space. The measurability argument follows
the private truncation helpers in `AnalysisBase.Lp.Marcinkiewicz`, replacing the cut-off by
Folland's radial clipping. The scaled layer-cake identity adapts the private
`lintegral_enorm_rpow_eq_layerCake_two` helper in the same earlier file. This module also
provides the distribution estimates, normalization, and sharp threshold estimates needed
for the finite and infinite output cases.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- Folland's bounded part `h_A`: retain `f` up to height `A`, and clip its norm above `A`. -/
def marcinkiewiczFull_hA {𝕜 X : Type*} [RCLike 𝕜] (A : ℝ) (f : X → 𝕜) : X → 𝕜 :=
  fun x => if ‖f x‖ ≤ A then f x else (A / ‖f x‖) • f x

/-- Folland's remaining part `g_A = f - h_A`. -/
def marcinkiewiczFull_gA {𝕜 X : Type*} [RCLike 𝕜] (A : ℝ) (f : X → 𝕜) : X → 𝕜 :=
  f - marcinkiewiczFull_hA A f

theorem marcinkiewiczFull_gA_add_hA {𝕜 X : Type*} [RCLike 𝕜] (A : ℝ) (f : X → 𝕜) :
    marcinkiewiczFull_gA A f + marcinkiewiczFull_hA A f = f := by
  exact sub_add_cancel _ _

theorem marcinkiewiczFull_hA_of_le {𝕜 X : Type*} [RCLike 𝕜] {A : ℝ} {f : X → 𝕜}
    {x : X} (hx : ‖f x‖ ≤ A) : marcinkiewiczFull_hA A f x = f x := by
  simp [marcinkiewiczFull_hA, hx]

theorem marcinkiewiczFull_hA_of_lt {𝕜 X : Type*} [RCLike 𝕜] {A : ℝ} {f : X → 𝕜}
    {x : X} (hx : A < ‖f x‖) : marcinkiewiczFull_hA A f x = (A / ‖f x‖) • f x := by
  simp [marcinkiewiczFull_hA, hx.not_ge]

theorem marcinkiewiczFull_gA_of_le {𝕜 X : Type*} [RCLike 𝕜] {A : ℝ} {f : X → 𝕜}
    {x : X} (hx : ‖f x‖ ≤ A) : marcinkiewiczFull_gA A f x = 0 := by
  simp [marcinkiewiczFull_gA, marcinkiewiczFull_hA_of_le hx]

/-- The bounded part has norm `min ‖f x‖ A`. -/
theorem norm_marcinkiewiczFull_hA {𝕜 X : Type*} [RCLike 𝕜] {A : ℝ} (hA : 0 ≤ A)
    (f : X → 𝕜) (x : X) : ‖marcinkiewiczFull_hA A f x‖ = min ‖f x‖ A := by
  by_cases hx : ‖f x‖ ≤ A
  · rw [marcinkiewiczFull_hA_of_le hx, min_eq_left hx]
  · have hx' : A < ‖f x‖ := lt_of_not_ge hx
    have hn : ‖f x‖ ≠ 0 := (hA.trans_lt hx').ne'
    rw [marcinkiewiczFull_hA_of_lt hx', norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hA (norm_nonneg _)), div_mul_cancel₀ _ hn,
      min_eq_right hx'.le]

/-- The remaining part has norm `max (‖f x‖ - A) 0`. -/
theorem norm_marcinkiewiczFull_gA {𝕜 X : Type*} [RCLike 𝕜] {A : ℝ} (hA : 0 ≤ A)
    (f : X → 𝕜) (x : X) : ‖marcinkiewiczFull_gA A f x‖ = max (‖f x‖ - A) 0 := by
  by_cases hx : ‖f x‖ ≤ A
  · rw [marcinkiewiczFull_gA_of_le hx, norm_zero, max_eq_right (sub_nonpos.mpr hx)]
  · have hx' : A < ‖f x‖ := lt_of_not_ge hx
    have hn : 0 < ‖f x‖ := hA.trans_lt hx'
    have hdiv : A / ‖f x‖ ≤ 1 := (div_le_one hn).mpr hx'.le
    have hsub : f x - (A / ‖f x‖) • f x = (1 - A / ‖f x‖) • f x := by
      rw [sub_smul, one_smul]
    change ‖f x - marcinkiewiczFull_hA A f x‖ = _
    rw [marcinkiewiczFull_hA_of_lt hx', hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hdiv), sub_mul, one_mul,
      div_mul_cancel₀ _ hn.ne', max_eq_left (sub_nonneg.mpr hx'.le)]

/-- The distribution function of `g_A` is the distribution function of `f` shifted by `A`. -/
theorem measure_marcinkiewiczFull_gA_gt {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X]
    (μ : Measure X) {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 ≤ β) (f : X → 𝕜) :
    μ {x | β < ‖marcinkiewiczFull_gA A f x‖} = μ {x | β + A < ‖f x‖} := by
  congr 1
  ext x
  simp only [mem_ofPred_eq, norm_marcinkiewiczFull_gA hA, lt_max_iff]
  constructor
  · rintro (hx | hx)
    · linarith
    · exact (not_lt_of_ge hβ hx).elim
  · intro hx
    left
    linarith

/-- Below the clipping height, `h_A` and `f` have the same distribution function. -/
theorem measure_marcinkiewiczFull_hA_gt_of_lt {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] (μ : Measure X) {A β : ℝ} (hA : 0 ≤ A) (hβA : β < A)
    (f : X → 𝕜) :
    μ {x | β < ‖marcinkiewiczFull_hA A f x‖} = μ {x | β < ‖f x‖} := by
  congr 1
  ext x
  simp [norm_marcinkiewiczFull_hA hA, lt_min_iff, hβA]

/-- At or above the clipping height, the distribution function of `h_A` vanishes. -/
theorem measure_marcinkiewiczFull_hA_gt_of_le {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] (μ : Measure X) {A β : ℝ} (hA : 0 ≤ A) (hAβ : A ≤ β)
    (f : X → 𝕜) : μ {x | β < ‖marcinkiewiczFull_hA A f x‖} = 0 := by
  have hs : {x | β < ‖marcinkiewiczFull_hA A f x‖} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [norm_marcinkiewiczFull_hA hA]
    exact not_lt_of_ge ((min_le_right _ _).trans hAβ)
  rw [hs, measure_empty]

theorem aestronglyMeasurable_marcinkiewiczFull_hA {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    (A : ℝ) : AEStronglyMeasurable (marcinkiewiczFull_hA A f) μ := by
  exact AEStronglyMeasurable.piecewise
    (hf.norm.nullMeasurableSet_le aestronglyMeasurable_const) hf.restrict
    (((aestronglyMeasurable_const.div₀ hf.norm).smul hf).restrict)

theorem aestronglyMeasurable_marcinkiewiczFull_gA {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    (A : ℝ) : AEStronglyMeasurable (marcinkiewiczFull_gA A f) μ := by
  exact hf.sub (aestronglyMeasurable_marcinkiewiczFull_hA hf A)

/-- The clipped part has essential supremum at most `A`. -/
theorem eLpNorm_marcinkiewiczFull_hA_top_le {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (hA : 0 ≤ A) : eLpNorm (marcinkiewiczFull_hA A f) ∞ μ ≤ ENNReal.ofReal A := by
  rw [eLpNorm_exponent_top (aestronglyMeasurable_marcinkiewiczFull_hA hf A)]
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← ofReal_norm, norm_marcinkiewiczFull_hA hA]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Folland's clipped part always belongs to `L^∞`. -/
theorem memLp_marcinkiewiczFull_hA_top {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (hA : 0 ≤ A) : MemLp (marcinkiewiczFull_hA A f) ∞ μ := by
  exact (eLpNorm_marcinkiewiczFull_hA_top_le hf hA).trans_lt ENNReal.ofReal_lt_top

/-- The exact lower-tail identity in Folland's equation (6.29). -/
theorem eLpNorm_marcinkiewiczFull_hA_rpow_eq {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) :
    eLpNorm (marcinkiewiczFull_hA A f) (ENNReal.ofReal r) μ ^ r =
      ENNReal.ofReal r *
        ∫⁻ β in Ioo (0 : ℝ) A, μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (r - 1)) := by
  rw [lp_norm_distribution_function hr (aestronglyMeasurable_marcinkiewiczFull_hA hf A)]
  congr 1
  calc
    ∫⁻ β in Ioi (0 : ℝ),
        μ {x | β < ‖marcinkiewiczFull_hA A f x‖} * ENNReal.ofReal (β ^ (r - 1)) =
        ∫⁻ β in Ioi (0 : ℝ), (Iio A).indicator
          (fun β => μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (r - 1))) β := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun β _ => ?_
      by_cases hβA : β < A
      · rw [indicator_of_mem hβA, measure_marcinkiewiczFull_hA_gt_of_lt μ hA hβA]
      · rw [indicator_of_notMem hβA,
          measure_marcinkiewiczFull_hA_gt_of_le μ hA (le_of_not_gt hβA), zero_mul]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have hs : Iio A ∩ Ioi (0 : ℝ) = Ioo 0 A := by
        ext β
        simp [and_comm]
      rw [hs]

private lemma marcinkiewiczFull_lintegral_Ioi_add (F : ℝ → ℝ≥0∞) (A : ℝ) :
    ∫⁻ β in Ioi (0 : ℝ), F (β + A) = ∫⁻ β in Ioi A, F β := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  calc
    ∫⁻ β, (Ioi (0 : ℝ)).indicator (fun β => F (β + A)) β =
        ∫⁻ β, (Ioi A).indicator F (β + A) := by
      refine lintegral_congr fun β => ?_
      have hβ : 0 < β ↔ A < β + A := by
        constructor <;> intro h <;> linarith
      simp only [indicator_apply, mem_Ioi, hβ]
    _ = _ := lintegral_add_right_eq_self _ A

/-- The upper-tail bound in Folland's equation (6.29). -/
theorem eLpNorm_marcinkiewiczFull_gA_rpow_le {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) :
    eLpNorm (marcinkiewiczFull_gA A f) (ENNReal.ofReal r) μ ^ r ≤
      ENNReal.ofReal r *
        ∫⁻ β in Ioi A, μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (r - 1)) := by
  rw [lp_norm_distribution_function (zero_lt_one.trans_le hr)
    (aestronglyMeasurable_marcinkiewiczFull_gA hf A)]
  refine mul_le_mul_right ?_ _
  calc
    ∫⁻ β in Ioi (0 : ℝ),
        μ {x | β < ‖marcinkiewiczFull_gA A f x‖} * ENNReal.ofReal (β ^ (r - 1)) ≤
        ∫⁻ β in Ioi (0 : ℝ),
          μ {x | β + A < ‖f x‖} * ENNReal.ofReal ((β + A) ^ (r - 1)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
      rw [measure_marcinkiewiczFull_gA_gt μ hA hβ.le]
      refine mul_le_mul_right ?_ _
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow hβ.le (le_add_of_nonneg_right hA) (sub_nonneg.mpr hr))
    _ = _ := marcinkiewiczFull_lintegral_Ioi_add
      (fun β => μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (r - 1))) A

private lemma marcinkiewiczFull_memLp_of_rpow_bound {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {f g : X → 𝕜} {p r C : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : AEStronglyMeasurable g μ)
    (hbound : ∀ x, ‖g x‖ₑ ^ r ≤ ENNReal.ofReal C * ‖f x‖ₑ ^ p) :
    MemLp g (ENNReal.ofReal r) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ∞ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hf
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hr0
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hr.le]
  calc
    ∫⁻ x, ‖g x‖ₑ ^ r ∂μ ≤ ∫⁻ x, ENNReal.ofReal C * ‖f x‖ₑ ^ p ∂μ :=
      lintegral_mono hbound
    _ = ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- The upper part belongs to every lower positive `L^r` space. -/
theorem memLp_marcinkiewiczFull_gA {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {f : X → 𝕜} {A r p : ℝ} (hA : 0 < A) (hr : 0 < r) (hrp : r < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (marcinkiewiczFull_gA A f) (ENNReal.ofReal r) μ := by
  apply marcinkiewiczFull_memLp_of_rpow_bound (C := A ^ (r - p)) (hr.trans hrp) hr hf
    (aestronglyMeasurable_marcinkiewiczFull_gA hf.aestronglyMeasurable A)
  intro x
  by_cases hx : ‖f x‖ ≤ A
  · rw [marcinkiewiczFull_gA_of_le hx]
    simp [ENNReal.zero_rpow_of_pos hr]
  · have hx' : A < ‖f x‖ := lt_of_not_ge hx
    have hn : 0 < ‖f x‖ := hA.trans hx'
    have hnorm : ‖marcinkiewiczFull_gA A f x‖ ≤ ‖f x‖ := by
      rw [norm_marcinkiewiczFull_gA hA.le, max_le_iff]
      exact ⟨sub_le_self _ hA.le, norm_nonneg _⟩
    calc
      ‖marcinkiewiczFull_gA A f x‖ₑ ^ r ≤ ‖f x‖ₑ ^ r := by
        apply ENNReal.rpow_le_rpow _ hr.le
        simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hnorm
      _ ≤ ENNReal.ofReal (A ^ (r - p)) * ‖f x‖ₑ ^ p := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn,
          ENNReal.ofReal_rpow_of_pos hn,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
        apply ENNReal.ofReal_le_ofReal
        have hpow := Real.rpow_le_rpow hA.le hx'.le (sub_pos.mpr hrp).le
        have hsplit : ‖f x‖ ^ p = ‖f x‖ ^ r * ‖f x‖ ^ (p - r) := by
          rw [← Real.rpow_add hn]
          congr 1
          ring
        have hneg : A ^ (r - p) = (A ^ (p - r))⁻¹ := by
          rw [← Real.rpow_neg hA.le, neg_sub]
        rw [hneg, hsplit, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hA _)]
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn.le _)

/-- The clipped part belongs to every higher finite `L^r` space. -/
theorem memLp_marcinkiewiczFull_hA {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {f : X → 𝕜} {A p r : ℝ} (hA : 0 < A) (hp : 0 < p) (hpr : p < r)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (marcinkiewiczFull_hA A f) (ENNReal.ofReal r) μ := by
  apply marcinkiewiczFull_memLp_of_rpow_bound (C := A ^ (r - p)) hp (hp.trans hpr) hf
    (aestronglyMeasurable_marcinkiewiczFull_hA hf.aestronglyMeasurable A)
  intro x
  rw [← ofReal_norm, norm_marcinkiewiczFull_hA hA.le,
    ENNReal.ofReal_rpow_of_nonneg (le_min (norm_nonneg _) hA.le) (hp.trans hpr).le,
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : ‖f x‖ ≤ A
  · rw [min_eq_left hx]
    by_cases hn : ‖f x‖ = 0
    · simp [hn, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans hpr).ne']
    · have hn' : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      have hsplit : ‖f x‖ ^ r = ‖f x‖ ^ p * ‖f x‖ ^ (r - p) := by
        rw [← Real.rpow_add hn']
        congr 1
        ring
      rw [hsplit, mul_comm (A ^ (r - p))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn'.le hx (sub_pos.mpr hpr).le) (Real.rpow_nonneg hn'.le _)
  · have hx' : A < ‖f x‖ := lt_of_not_ge hx
    rw [min_eq_right hx'.le]
    have hsplit : A ^ r = A ^ (r - p) * A ^ p := by
      rw [← Real.rpow_add hA]
      congr 1
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA.le hx'.le hp.le)
      (Real.rpow_nonneg hA.le _)

/-- In Case I, the clipped decomposition lies in the operator's domain, and its bounded
part has image bounded by `C₁ A`. Taking `A = α / C₁` eliminates this part's tail at `α`. -/
theorem marcinkiewiczFull_top_decomposition {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p A : ℝ} (hp₀ : 0 < p₀) (hp₀p : p₀ < p) (hA : 0 < A) {C₁ : ℝ≥0}
    {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄, MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ ∞ μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ ∞ μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ ∞ μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    (hT₁ : ∀ ⦃g : X → 𝕜⦄, MemLp g ∞ μ → eLpNorm (T g) ∞ ν ≤ C₁ * eLpNorm g ∞ μ)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    AEStronglyMeasurable (T f) ν ∧
      AEStronglyMeasurable (T (marcinkiewiczFull_gA A f)) ν ∧
      AEStronglyMeasurable (T (marcinkiewiczFull_hA A f)) ν ∧
      (∀ᵐ y ∂ν, ‖T f y‖ ≤ ‖T (marcinkiewiczFull_gA A f) y‖ +
        ‖T (marcinkiewiczFull_hA A f) y‖) ∧
      (∀ᵐ y ∂ν, ‖T (marcinkiewiczFull_hA A f) y‖ ≤ (C₁ : ℝ) * A) := by
  have hg := memLp_marcinkiewiczFull_gA hA hp₀ hp₀p hf
  have hh := memLp_marcinkiewiczFull_hA_top hf.aestronglyMeasurable hA.le
  have hz₀ : MemLp (0 : X → 𝕜) (ENNReal.ofReal p₀) μ := by simp [MemLp]
  have hz₁ : MemLp (0 : X → 𝕜) ∞ μ := by simp [MemLp]
  have hgT : AEStronglyMeasurable (T (marcinkiewiczFull_gA A f)) ν := by
    simpa only [add_zero] using hT_meas hg hz₁
  have hhT : AEStronglyMeasurable (T (marcinkiewiczFull_hA A f)) ν := by
    simpa only [zero_add] using hT_meas hz₀ hh
  have hfT : AEStronglyMeasurable (T f) ν := by
    simpa only [marcinkiewiczFull_gA_add_hA] using hT_meas hg hh
  have hadd : ∀ᵐ y ∂ν, ‖T f y‖ ≤ ‖T (marcinkiewiczFull_gA A f) y‖ +
      ‖T (marcinkiewiczFull_hA A f) y‖ := by
    simpa only [add_zero, zero_add, marcinkiewiczFull_gA_add_hA] using hT_add hg hz₁ hz₀ hh
  refine ⟨hfT, hgT, hhT, hadd, ?_⟩
  have hess : eLpNormEssSup (T (marcinkiewiczFull_hA A f)) ν ≤
      ENNReal.ofReal ((C₁ : ℝ) * A) := by
    calc
      eLpNormEssSup (T (marcinkiewiczFull_hA A f)) ν =
          eLpNorm (T (marcinkiewiczFull_hA A f)) ∞ ν :=
        (eLpNorm_exponent_top hhT).symm
      _ ≤ C₁ * eLpNorm (marcinkiewiczFull_hA A f) ∞ μ := hT₁ hh
      _ ≤ C₁ * ENNReal.ofReal A :=
        mul_le_mul_right (eLpNorm_marcinkiewiczFull_hA_top_le hf.aestronglyMeasurable hA.le) _
      _ = ENNReal.ofReal ((C₁ : ℝ) * A) := by
        rw [ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  filter_upwards [ae_le_eLpNormEssSup (f := T (marcinkiewiczFull_hA A f)) (μ := ν)] with y hy
  have hle := hy.trans hess
  rw [← ofReal_norm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C₁.coe_nonneg hA.le)).mp hle

/-- A positively homogeneous estimate on the unit sphere extends to every input.
The zero-norm case is kept explicit, since an operator need not act on equivalence classes. -/
theorem marcinkiewiczFull_bound_of_normalized
    {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p q : ℝ≥0∞} {B : ℝ≥0}
    {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃g : X → 𝕜⦄, MemLp g p μ → AEStronglyMeasurable (T g) ν)
    (hT_smul : ∀ ⦃g : X → 𝕜⦄, MemLp g p μ → ∀ c : ℝ, 0 < c →
      ∀ᵐ y ∂ν, ‖T (c • g) y‖ = c * ‖T g y‖)
    (hT_zero : ∀ ⦃g : X → 𝕜⦄, MemLp g p μ → eLpNorm g p μ = 0 → eLpNorm (T g) q ν = 0)
    (hunit : ∀ ⦃g : X → 𝕜⦄, MemLp g p μ → eLpNorm g p μ = 1 → eLpNorm (T g) q ν ≤ B)
    {f : X → 𝕜} (hf : MemLp f p μ) :
    MemLp (T f) q ν ∧ eLpNorm (T f) q ν ≤ B * eLpNorm f p μ := by
  have hbound : eLpNorm (T f) q ν ≤ B * eLpNorm f p μ := by
    by_cases hzero : eLpNorm f p μ = 0
    · rw [hT_zero hf hzero, hzero, mul_zero]
    let c : ℝ := (eLpNorm f p μ).toReal⁻¹
    have hc : 0 < c := inv_pos.mpr (ENNReal.toReal_pos hzero hf.eLpNorm_ne_top)
    have hcE : ENNReal.ofReal c = (eLpNorm f p μ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hzero hf.eLpNorm_ne_top),
        ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
    have hcf : MemLp (c • f) p μ := hf.const_smul c
    have hcnorm : eLpNorm (c • f) p μ = 1 := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hc, hcE,
        ENNReal.inv_mul_cancel hzero hf.eLpNorm_ne_top]
    have hhom : eLpNorm (T (c • f)) q ν =
        ENNReal.ofReal c * eLpNorm (T f) q ν := by
      calc
        eLpNorm (T (c • f)) q ν = eLpNorm (c • T f) q ν := by
          apply eLpNorm_congr_norm_ae (hT_meas hcf) ((hT_meas hf).const_smul c)
          filter_upwards [hT_smul hf c hc] with y hy
          simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc] using hy
        _ = _ := by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hc]
    have hunit' := hunit hcf hcnorm
    rw [hhom, hcE] at hunit'
    have hmul := mul_le_mul_right hunit' (eLpNorm f p μ)
    rw [← mul_assoc, ENNReal.mul_inv_cancel hzero hf.eLpNorm_ne_top, one_mul] at hmul
    simpa only [mul_comm] using hmul
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf), hbound⟩

/-- The clipped pieces lie in the two finite endpoint spaces and satisfy (6.31). -/
theorem marcinkiewiczFull_finite_decomposition {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {p₀ p₁ p A : ℝ} (hp₀ : 0 < p₀) (hp₀p : p₀ < p) (hpp₁ : p < p₁) (hA : 0 < A)
    {T : (X → 𝕜) → Y → 𝕜}
    (hT_meas : ∀ ⦃f₀ f₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      AEStronglyMeasurable (T (f₀ + f₁)) ν)
    (hT_add : ∀ ⦃f₀ f₁ g₀ g₁ : X → 𝕜⦄,
      MemLp f₀ (ENNReal.ofReal p₀) μ → MemLp f₁ (ENNReal.ofReal p₁) μ →
      MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      ∀ᵐ y ∂ν, ‖T (f₀ + f₁ + (g₀ + g₁)) y‖ ≤
        ‖T (f₀ + f₁) y‖ + ‖T (g₀ + g₁) y‖)
    {f : X → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    AEStronglyMeasurable (T f) ν ∧
      AEStronglyMeasurable (T (marcinkiewiczFull_gA A f)) ν ∧
      AEStronglyMeasurable (T (marcinkiewiczFull_hA A f)) ν ∧
      (∀ᵐ y ∂ν, ‖T f y‖ ≤ ‖T (marcinkiewiczFull_gA A f) y‖ +
        ‖T (marcinkiewiczFull_hA A f) y‖) := by
  have hg := memLp_marcinkiewiczFull_gA hA hp₀ hp₀p hf
  have hh := memLp_marcinkiewiczFull_hA hA (hp₀.trans hp₀p) hpp₁ hf
  have hz₀ : MemLp (0 : X → 𝕜) (ENNReal.ofReal p₀) μ := by simp [MemLp]
  have hz₁ : MemLp (0 : X → 𝕜) (ENNReal.ofReal p₁) μ := by simp [MemLp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [marcinkiewiczFull_gA_add_hA] using hT_meas hg hh
  · simpa only [add_zero] using hT_meas hg hz₁
  · simpa only [zero_add] using hT_meas hz₀ hh
  · simpa only [add_zero, zero_add, marcinkiewiczFull_gA_add_hA] using hT_add hg hz₁ hz₀ hh

/-- The norm of the clipped lower part varies measurably with the clipping height. -/
theorem marcinkiewiczFull_hA_norm_measurable
    {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {f : X → 𝕜} (hf : AEStronglyMeasurable f μ) (r : ℝ≥0∞) :
    Measurable (fun A : ℝ => eLpNorm (marcinkiewiczFull_hA (max A 0) f) r μ) := by
  apply Monotone.measurable
  intro A B hAB
  apply eLpNorm_mono (aestronglyMeasurable_marcinkiewiczFull_hA hf _)
  intro x
  rw [norm_marcinkiewiczFull_hA (le_max_right A 0),
    norm_marcinkiewiczFull_hA (le_max_right B 0)]
  exact min_le_min_left _ (max_le_max_right _ hAB)

/-- Positive dilation in a Lebesgue integral on the positive half-line. -/
theorem marcinkiewiczFull_lintegral_dilation (F : ℝ → ℝ≥0∞) {d : ℝ} (hd : 0 < d) :
    ∫⁻ a in Ioi (0 : ℝ), F a =
      ENNReal.ofReal d * ∫⁻ a in Ioi (0 : ℝ), F (d * a) := by
  let G : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator F
  have hm : ENNReal.ofReal d • Measure.map (fun a : ℝ => d * a) volume = volume := by
    simpa only [abs_of_pos hd] using Real.smul_map_volume_mul_left hd.ne'
  have he := lintegral_map_equiv (μ := volume) G
    (Homeomorph.mulLeft₀ d hd.ne').toMeasurableEquiv
  change (∫⁻ a, G a ∂Measure.map (fun a : ℝ => d * a) volume) = ∫⁻ a, G (d * a) at he
  have hG : (fun a => G (d * a)) = (Ioi (0 : ℝ)).indicator (fun a => F (d * a)) := by
    ext a
    simp only [G, indicator_apply, mem_Ioi, mul_pos_iff_of_pos_left hd]
  have h := calc
    (∫⁻ a, G a) = ∫⁻ a, G a ∂(ENNReal.ofReal d •
        Measure.map (fun a : ℝ => d * a) volume) := by rw [hm]
    _ = ENNReal.ofReal d * ∫⁻ a, G (d * a) := by
      rw [lintegral_smul_measure, smul_eq_mul, he]
  rw [hG] at h
  simpa only [G, lintegral_indicator measurableSet_Ioi] using h

/-- The weighted height integral scales by `d ^ k`, including negative `k`.
This supplies Folland's substitution `A = (α / d) ^ σ` in Cases II and III. -/
theorem marcinkiewiczFull_weighted_dilation (F : ℝ → ℝ≥0∞) (k : ℝ) {d : ℝ}
    (hd : 0 < d) :
    ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) * F (a / d) =
      ENNReal.ofReal (d ^ k) *
        ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) * F a := by
  rw [marcinkiewiczFull_lintegral_dilation _ hd]
  have hinner : (∫⁻ a in Ioi (0 : ℝ),
      (ENNReal.ofReal (d * a)) ^ (k - 1) * F (d * a / d)) =
      ENNReal.ofReal (d ^ (k - 1)) *
        ∫⁻ a in Ioi (0 : ℝ), (ENNReal.ofReal a) ^ (k - 1) * F a := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    change 0 < a at ha
    rw [mul_div_cancel_left₀ _ hd.ne', ENNReal.ofReal_rpow_of_pos (mul_pos hd ha),
      Real.mul_rpow hd.le ha.le, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
      ← ENNReal.ofReal_rpow_of_pos ha]
    ac_rfl
  rw [hinner, ← mul_assoc, ← ENNReal.ofReal_mul hd.le]
  congr 2
  calc
    d * d ^ (k - 1) = d ^ (1 : ℝ) * d ^ (k - 1) := by rw [Real.rpow_one]
    _ = d ^ (1 + (k - 1)) := (Real.rpow_add hd _ _).symm
    _ = d ^ k := by congr 1; ring

private theorem marcinkiewiczFull_cutoff_rpow_bound
    {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p r A : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    {S : Set ℝ} (hS : MeasurableSet S) (hSpos : S ⊆ Ioi (0 : ℝ))
    (hpow : ∀ β ∈ S, β ^ (r - p) ≤ A ^ (r - p)) {G : ℝ≥0∞}
    (hG : G ≤ ENNReal.ofReal r *
      ∫⁻ β in S, μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (r - 1))) :
    G ≤ ENNReal.ofReal (r / p * A ^ (r - p)) *
      eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hJ : (∫⁻ β in Ioi (0 : ℝ), μ {x | β < ‖f x‖} *
      ENNReal.ofReal (β ^ (p - 1))) =
      (ENNReal.ofReal p)⁻¹ * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    rw [lp_norm_distribution_function hp hf, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]
  have hI : (∫⁻ β in S, μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (r - 1))) ≤
      ENNReal.ofReal (A ^ (r - p)) *
        ∫⁻ β in Ioi (0 : ℝ), μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (p - 1)) := by
    calc
      _ ≤ ∫⁻ β in S, ENNReal.ofReal (A ^ (r - p)) *
          (μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (p - 1))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS] with β hβ
        have hβpos : 0 < β := hSpos hβ
        have he : β ^ (r - 1) = β ^ (r - p) * β ^ (p - 1) := by
          rw [← Real.rpow_add hβpos]
          congr 1
          ring
        rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg hβpos.le _)]
        calc
          _ = ENNReal.ofReal (β ^ (r - p)) *
              (μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (p - 1))) := by ac_rfl
          _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hpow β hβ)) _
      _ = ENNReal.ofReal (A ^ (r - p)) *
          ∫⁻ β in S, μ {x | β < ‖f x‖} * ENNReal.ofReal (β ^ (p - 1)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (lintegral_mono_set hSpos) _
  calc
    G ≤ ENNReal.ofReal r * (ENNReal.ofReal (A ^ (r - p)) *
        ((ENNReal.ofReal p)⁻¹ * eLpNorm f (ENNReal.ofReal p) μ ^ p)) := by
      rw [← hJ]
      exact hG.trans (mul_le_mul_right hI _)
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hp]
      calc
        _ = (ENNReal.ofReal r * ENNReal.ofReal p⁻¹ * ENNReal.ofReal (A ^ (r - p))) *
            eLpNorm f (ENNReal.ofReal p) μ ^ p := by ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul hr,
            ← ENNReal.ofReal_mul (mul_nonneg hr (inv_nonneg.mpr hp.le))]
          simp only [div_eq_mul_inv]

/-- The sharp low-part power estimate used in Folland's Case II. -/
theorem marcinkiewiczFull_hA_rpow_bound
    {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p r A : ℝ} (hp : 0 < p) (hpr : p < r) (hA : 0 < A) :
    eLpNorm (marcinkiewiczFull_hA A f) (ENNReal.ofReal r) μ ^ r ≤
      ENNReal.ofReal (r / p * A ^ (r - p)) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  apply marcinkiewiczFull_cutoff_rpow_bound hf hp (hp.trans hpr).le measurableSet_Ioo
    (fun _ hβ => hβ.1)
  · intro β hβ
    exact Real.rpow_le_rpow hβ.1.le hβ.2.le (sub_pos.mpr hpr).le
  · exact (eLpNorm_marcinkiewiczFull_hA_rpow_eq hf hA.le (hp.trans hpr)).le

/-- The sharp high-part power estimate used in Folland's Case III. -/
theorem marcinkiewiczFull_gA_rpow_bound
    {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p r A : ℝ} (hr : 1 ≤ r) (hrp : r < p) (hA : 0 < A) :
    eLpNorm (marcinkiewiczFull_gA A f) (ENNReal.ofReal r) μ ^ r ≤
      ENNReal.ofReal (r / p * A ^ (r - p)) * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  apply marcinkiewiczFull_cutoff_rpow_bound hf (zero_lt_one.trans_le hr |>.trans hrp)
    (zero_le_one.trans hr) measurableSet_Ioi (fun _ hβ => hA.trans hβ)
  · intro β hβ
    exact Real.rpow_le_rpow_of_nonpos hA hβ.le (sub_neg.mpr hrp).le
  · exact eLpNorm_marcinkiewiczFull_gA_rpow_le hf hA.le hr

/-- Folland's rescaled layer-cake identity (6.30) for arbitrary measures. -/
theorem marcinkiewiczFull_layerCake_two {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup β] {p : ℝ} (hp : 0 < p)
    {f : α → β} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ =
      ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal p *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal (2 * t) < ‖f x‖ₑ} * ENNReal.ofReal (t ^ (p - 1))) := by
  set g : α → ℝ := fun x => ‖f x‖ / 2 with g_def
  have hg_nn : 0 ≤ᵐ[μ] g :=
    Filter.Eventually.of_forall fun x => div_nonneg (norm_nonneg (f x)) zero_le_two
  have hg_meas : AEMeasurable g μ := hf.norm.aemeasurable.div aemeasurable_const
  have hLC := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μ) hg_nn hg_meas hp
  have h_two_p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h_two_p_ofReal_pos : 0 < ENNReal.ofReal ((2 : ℝ) ^ p) :=
    ENNReal.ofReal_pos.mpr h_two_p_pos
  have h_two_p_ne_top : ENNReal.ofReal ((2 : ℝ) ^ p) ≠ ∞ := ENNReal.ofReal_ne_top
  have h_two_p_inv_ne_top : (ENNReal.ofReal ((2 : ℝ) ^ p))⁻¹ ≠ ∞ := by
    rw [Ne, ENNReal.inv_eq_top]; exact h_two_p_ofReal_pos.ne'
  have h_LHS_eq :
      ∫⁻ x, ENNReal.ofReal (g x ^ p) ∂μ =
        (ENNReal.ofReal ((2 : ℝ) ^ p))⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ h_two_p_inv_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards with x
    change ENNReal.ofReal ((‖f x‖ / 2) ^ p) = (ENNReal.ofReal ((2 : ℝ) ^ p))⁻¹ * ‖f x‖ₑ ^ p
    have h_fx_nn : 0 ≤ ‖f x‖ := norm_nonneg _
    rw [Real.div_rpow h_fx_nn (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_div_of_pos h_two_p_pos,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg h_fx_nn hp.le, ENNReal.div_eq_inv_mul]
  rw [h_LHS_eq] at hLC
  have h_RHS_eq :
      (∫⁻ t in Set.Ioi (0 : ℝ), μ {a | t < g a} * ENNReal.ofReal (t ^ (p - 1))) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {a | ENNReal.ofReal (2 * t) < ‖f a‖ₑ} * ENNReal.ofReal (t ^ (p - 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_nn : (0 : ℝ) ≤ 2 * t := by linarith [mem_Ioi.mp ht]
    congr 2; ext a; simp only [g_def, Set.mem_ofPred_eq]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm t 2, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn]
  rw [h_RHS_eq] at hLC
  have hkey := congr_arg (ENNReal.ofReal ((2 : ℝ) ^ p) * ·) hLC
  rw [← mul_assoc, ENNReal.mul_inv_cancel h_two_p_ofReal_pos.ne' h_two_p_ne_top, one_mul] at hkey
  exact hkey

/-- Folland's distribution estimate (6.31), for an almost everywhere norm inequality. -/
theorem marcinkiewiczFull_distribution_add_le
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u v w : Y → F} (h : ∀ᵐ y ∂ν, ‖u y‖ ≤ ‖v y‖ + ‖w y‖) (α : ℝ) :
    ν {y | 2 * α < ‖u y‖} ≤ ν {y | α < ‖v y‖} + ν {y | α < ‖w y‖} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [h] with y hy hα
  by_contra hn
  have hv : ‖v y‖ ≤ α := not_lt.mp (fun hv => hn (Or.inl hv))
  have hw : ‖w y‖ ≤ α := not_lt.mp (fun hw => hn (Or.inr hw))
  linarith

/-- Raising a weak-type estimate to its positive exponent gives a distribution bound. -/
theorem marcinkiewiczFull_distribution_rpow_le
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞}
    (h : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖u y‖ₑ} ^ (1 / q)) ≤ K)
    (s : ℝ≥0∞) : s ^ q * ν {y | s < ‖u y‖ₑ} ≤ K ^ q := by
  have hb := (le_iSup (fun s : ℝ≥0∞ => s * ν {y | s < ‖u y‖ₑ} ^ (1 / q)) s).trans h
  have hp := ENNReal.rpow_le_rpow hb hq.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one] at hp

/-- A finite weak-type bound controls the distribution at every positive real height. -/
theorem marcinkiewiczFull_distribution_le
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞}
    (h : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖u y‖ₑ} ^ (1 / q)) ≤ K)
    {α : ℝ} (hα : 0 < α) :
    ν {y | α < ‖u y‖} ≤ (K / ENNReal.ofReal α) ^ q := by
  have hs : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hb := marcinkiewiczFull_distribution_rpow_le hq h (ENNReal.ofReal α)
  have he : {y | ENNReal.ofReal α < ‖u y‖ₑ} = {y | α < ‖u y‖} := by
    ext y
    rw [mem_ofPred_eq, mem_ofPred_eq, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα.le]
  rw [he] at hb
  rw [ENNReal.div_rpow_of_nonneg _ _ hq.le]
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hα) ENNReal.ofReal_ne_top).ne')
    (Or.inl (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top))).mpr
      (by simpa only [mul_comm] using hb)

/-- A bound on the essential supremum annihilates every strictly larger level set. -/
theorem marcinkiewiczFull_distribution_eq_zero_of_top_le
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} (hu : AEStronglyMeasurable u ν) {α : ℝ} (hα : 0 ≤ α)
    (h : eLpNorm u ∞ ν ≤ ENNReal.ofReal α) : ν {y | α < ‖u y‖} = 0 := by
  rw [eLpNorm_exponent_top hu] at h
  apply measure_mono_null (t := {y | ¬ ‖u y‖ₑ ≤ eLpNormEssSup u ν})
  · intro y hy hn
    have h' : ENNReal.ofReal α < ‖u y‖ₑ := by
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα]
      exact hy
    exact (not_lt_of_ge (hn.trans h)) h'
  · exact ae_iff.mp (ae_le_eLpNormEssSup (f := u))

/-- A zero weak quasi-norm forces a function to vanish almost everywhere. -/
theorem marcinkiewiczFull_ae_eq_zero_of_weak_eq_zero
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} {q : ℝ} (hq : 0 < q)
    (h : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖u y‖ₑ} ^ (1 / q)) ≤ 0) :
    u =ᵐ[ν] 0 := by
  have hz : ∀ α : ℝ, 0 < α → ν {y | α < ‖u y‖} = 0 := by
    intro α hα
    apply le_antisymm _ zero_le
    have hb := marcinkiewiczFull_distribution_le hq h hα
    simpa only [ENNReal.zero_div, ENNReal.zero_rpow_of_pos hq] using hb
  have hb : ∀ᵐ y ∂ν, ‖u y‖ ≤ 0 := by
    rw [ae_le_const_iff_forall_gt_measure_zero]
    intro b hb
    apply measure_mono_null (t := {y | b / 2 < ‖u y‖})
    · intro y hy
      dsimp only [mem_ofPred_eq] at *
      linarith
    · exact hz (b / 2) (by linarith)
  filter_upwards [hb] with y hy
  exact norm_eq_zero.mp (le_antisymm hy (norm_nonneg _))

/-- The `eLpNorm` form of Folland's rescaled layer-cake identity (6.30). -/
theorem marcinkiewiczFull_eLpNorm_layerCake_two
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} (hu : AEStronglyMeasurable u ν) {q : ℝ} (hq : 0 < q) :
    eLpNorm u (ENNReal.ofReal q) ν ^ q =
      ENNReal.ofReal ((2 : ℝ) ^ q) * (ENNReal.ofReal q *
        ∫⁻ α in Ioi (0 : ℝ),
          ν {y | ENNReal.ofReal (2 * α) < ‖u y‖ₑ} * ENNReal.ofReal (α ^ (q - 1))) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hu, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
  exact marcinkiewiczFull_layerCake_two hq hu

/-- In Case I, the distribution term belonging to the bounded part vanishes. -/
theorem marcinkiewiczFull_distribution_top_split_le
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u v w : Y → F} (hw : AEStronglyMeasurable w ν)
    (hsub : ∀ᵐ y ∂ν, ‖u y‖ ≤ ‖v y‖ + ‖w y‖)
    {q : ℝ} (hq : 0 < q) {K : ℝ≥0∞}
    (hweak : (⨆ s : ℝ≥0∞, s * ν {y | s < ‖v y‖ₑ} ^ (1 / q)) ≤ K)
    {α : ℝ} (hα : 0 < α) (htop : eLpNorm w ∞ ν ≤ ENNReal.ofReal α) :
    ν {y | 2 * α < ‖u y‖} ≤ (K / ENNReal.ofReal α) ^ q := by
  have h := marcinkiewiczFull_distribution_add_le hsub α
  rw [marcinkiewiczFull_distribution_eq_zero_of_top_le hw hα.le htop, add_zero] at h
  exact h.trans (marcinkiewiczFull_distribution_le hq hweak hα)

/-- Integrating the weak tail estimate reduces Case I to its truncation moment. -/
theorem marcinkiewiczFull_norm_rpow_le_of_distribution
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} (hu : AEStronglyMeasurable u ν) {q₀ q : ℝ}
    (hq₀ : 0 < q₀) (hq : 0 < q) {C : ℝ≥0} {N : ℝ → ℝ≥0∞} {L : ℝ≥0∞}
    (hlevel : ∀ α : ℝ, 0 < α →
      ν {y | 2 * α < ‖u y‖} ≤ ((C : ℝ≥0∞) * N α / ENNReal.ofReal α) ^ q₀)
    (hmoment : (∫⁻ α in Ioi (0 : ℝ),
      (ENNReal.ofReal α) ^ (q - q₀ - 1) * N α ^ q₀) ≤ L) :
    eLpNorm u (ENNReal.ofReal q) ν ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal q * (C : ℝ≥0∞) ^ q₀ * L := by
  have htail : (∫⁻ α in Ioi (0 : ℝ),
      ν {y | ENNReal.ofReal (2 * α) < ‖u y‖ₑ} * ENNReal.ofReal (α ^ (q - 1))) ≤
      (C : ℝ≥0∞) ^ q₀ * L := by
    calc
      _ ≤ ∫⁻ α in Ioi (0 : ℝ), (C : ℝ≥0∞) ^ q₀ *
          ((ENNReal.ofReal α) ^ (q - q₀ - 1) * N α ^ q₀) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
        change 0 < α at hα
        have hs : {y | ENNReal.ofReal (2 * α) < ‖u y‖ₑ} =
            {y | 2 * α < ‖u y‖} := by
          ext y
          rw [mem_ofPred_eq, mem_ofPred_eq, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
        rw [hs]
        calc
          _ ≤ (((C : ℝ≥0∞) * N α / ENNReal.ofReal α) ^ q₀) *
              ENNReal.ofReal (α ^ (q - 1)) := by
            gcongr
            exact hlevel α hα
          _ = _ := by
            have hexp : (ENNReal.ofReal α) ^ (q - q₀ - 1) =
                (ENNReal.ofReal α) ^ (q - 1) / (ENNReal.ofReal α) ^ q₀ := by
              rw [show q - q₀ - 1 = (q - 1) - q₀ by ring,
                ENNReal.rpow_sub _ _ (ENNReal.ofReal_pos.mpr hα).ne'
                  ENNReal.ofReal_ne_top]
            rw [ENNReal.div_rpow_of_nonneg _ _ hq₀.le,
              ENNReal.mul_rpow_of_nonneg _ _ hq₀.le,
              ← ENNReal.ofReal_rpow_of_pos hα, hexp]
            simp only [div_eq_mul_inv]
            ac_rfl
      _ = (C : ℝ≥0∞) ^ q₀ * (∫⁻ α in Ioi (0 : ℝ),
          (ENNReal.ofReal α) ^ (q - q₀ - 1) * N α ^ q₀) :=
        lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq₀.le ENNReal.coe_ne_top)
      _ ≤ (C : ℝ≥0∞) ^ q₀ * L := by gcongr
  rw [marcinkiewiczFull_eLpNorm_layerCake_two hu hq]
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal q * ((C : ℝ≥0∞) ^ q₀ * L)) := by gcongr
    _ = _ := by ac_rfl

private lemma marcinkiewiczFull_weak_weight {q₀ q α : ℝ} (hq₀ : 0 < q₀)
    (hα : 0 < α) (C N : ℝ≥0∞) :
    (C * N / ENNReal.ofReal α) ^ q₀ * ENNReal.ofReal (α ^ (q - 1)) =
      C ^ q₀ * ((ENNReal.ofReal α) ^ (q - q₀ - 1) * N ^ q₀) := by
  have hexp : (ENNReal.ofReal α) ^ (q - q₀ - 1) =
      (ENNReal.ofReal α) ^ (q - 1) / (ENNReal.ofReal α) ^ q₀ := by
    rw [show q - q₀ - 1 = (q - 1) - q₀ by ring,
      ENNReal.rpow_sub _ _ (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]
  rw [ENNReal.div_rpow_of_nonneg _ _ hq₀.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ← ENNReal.ofReal_rpow_of_pos hα, hexp]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Integrating the sum of the two weak tails gives the two terms in Folland's constant. -/
theorem marcinkiewiczFull_norm_rpow_le_of_two_distributions
    {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F] {ν : Measure Y}
    {u : Y → F} (hu : AEStronglyMeasurable u ν) {q₀ q₁ q : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq : 0 < q) {C₀ C₁ : ℝ≥0}
    {N₀ N₁ : ℝ → ℝ≥0∞} {L₀ L₁ : ℝ≥0∞}
    (hN₁ : AEMeasurable N₁ (volume.restrict (Ioi (0 : ℝ))))
    (hlevel : ∀ α : ℝ, 0 < α → ν {y | 2 * α < ‖u y‖} ≤
      ((C₀ : ℝ≥0∞) * N₀ α / ENNReal.ofReal α) ^ q₀ +
        ((C₁ : ℝ≥0∞) * N₁ α / ENNReal.ofReal α) ^ q₁)
    (hmoment₀ : (∫⁻ α in Ioi (0 : ℝ),
      (ENNReal.ofReal α) ^ (q - q₀ - 1) * N₀ α ^ q₀) ≤ L₀)
    (hmoment₁ : (∫⁻ α in Ioi (0 : ℝ),
      (ENNReal.ofReal α) ^ (q - q₁ - 1) * N₁ α ^ q₁) ≤ L₁) :
    eLpNorm u (ENNReal.ofReal q) ν ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal q *
      ((C₀ : ℝ≥0∞) ^ q₀ * L₀ + (C₁ : ℝ≥0∞) ^ q₁ * L₁) := by
  have htail : (∫⁻ α in Ioi (0 : ℝ),
      ν {y | ENNReal.ofReal (2 * α) < ‖u y‖ₑ} * ENNReal.ofReal (α ^ (q - 1))) ≤
      (C₀ : ℝ≥0∞) ^ q₀ * L₀ + (C₁ : ℝ≥0∞) ^ q₁ * L₁ := by
    calc
      _ ≤ ∫⁻ α in Ioi (0 : ℝ),
          (C₀ : ℝ≥0∞) ^ q₀ * ((ENNReal.ofReal α) ^ (q - q₀ - 1) * N₀ α ^ q₀) +
            (C₁ : ℝ≥0∞) ^ q₁ * ((ENNReal.ofReal α) ^ (q - q₁ - 1) * N₁ α ^ q₁) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
        change 0 < α at hα
        have hs : {y | ENNReal.ofReal (2 * α) < ‖u y‖ₑ} =
            {y | 2 * α < ‖u y‖} := by
          ext y
          rw [mem_ofPred_eq, mem_ofPred_eq, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
        rw [hs]
        calc
          _ ≤ (((C₀ : ℝ≥0∞) * N₀ α / ENNReal.ofReal α) ^ q₀ +
              ((C₁ : ℝ≥0∞) * N₁ α / ENNReal.ofReal α) ^ q₁) *
                ENNReal.ofReal (α ^ (q - 1)) := mul_le_mul_left (hlevel α hα) _
          _ = _ := by
            rw [add_mul, marcinkiewiczFull_weak_weight hq₀ hα,
              marcinkiewiczFull_weak_weight hq₁ hα]
      _ = (C₀ : ℝ≥0∞) ^ q₀ * (∫⁻ α in Ioi (0 : ℝ),
          (ENNReal.ofReal α) ^ (q - q₀ - 1) * N₀ α ^ q₀) +
            (C₁ : ℝ≥0∞) ^ q₁ * (∫⁻ α in Ioi (0 : ℝ),
              (ENNReal.ofReal α) ^ (q - q₁ - 1) * N₁ α ^ q₁) := by
        have hm : AEMeasurable (fun α : ℝ => (C₁ : ℝ≥0∞) ^ q₁ *
            ((ENNReal.ofReal α) ^ (q - q₁ - 1) * N₁ α ^ q₁))
            (volume.restrict (Ioi (0 : ℝ))) :=
          aemeasurable_const.mul
            ((measurable_id.ennreal_ofReal.pow_const _).aemeasurable.mul (hN₁.pow_const _))
        rw [lintegral_add_right' _ hm,
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hq₀.le ENNReal.coe_ne_top),
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hq₁.le ENNReal.coe_ne_top)]
      _ ≤ _ := add_le_add (mul_le_mul_right hmoment₀ _) (mul_le_mul_right hmoment₁ _)
  rw [marcinkiewiczFull_eLpNorm_layerCake_two hu hq]
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (ENNReal.ofReal q *
        ((C₀ : ℝ≥0∞) ^ q₀ * L₀ + (C₁ : ℝ≥0∞) ^ q₁ * L₁)) := by gcongr
    _ = _ := by ac_rfl

theorem marcinkiewiczFull_root_two_coefficients {q₀ q₁ q a₀ a₁ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq : 0 < q) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    {C₀ C₁ : ℝ≥0} {N : ℝ≥0∞}
    (h : N ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal q *
      ((C₀ : ℝ≥0∞) ^ q₀ * ENNReal.ofReal a₀ +
        (C₁ : ℝ≥0∞) ^ q₁ * ENNReal.ofReal a₁)) :
    N ≤ ENNReal.ofReal (2 * (q * ((C₀ : ℝ) ^ q₀ * a₀ + (C₁ : ℝ) ^ q₁ * a₁)) ^
      (1 / q)) := by
  let K := q * ((C₀ : ℝ) ^ q₀ * a₀ + (C₁ : ℝ) ^ q₁ * a₁)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hB : 0 ≤ 2 * K ^ (1 / q) := by positivity
  have hBpow : (2 * K ^ (1 / q)) ^ q = (2 : ℝ) ^ q * K := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hK _), ← Real.rpow_mul hK,
      one_div_mul_cancel hq.ne', Real.rpow_one]
  have hCpow (C : ℝ≥0) (v : ℝ) (hv : 0 < v) :
      (C : ℝ≥0∞) ^ v = ENNReal.ofReal ((C : ℝ) ^ v) := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hv.le]
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  change N ^ q ≤ ENNReal.ofReal (2 * K ^ (1 / q)) ^ q
  rw [ENNReal.ofReal_rpow_of_nonneg hB hq.le, hBpow]
  convert h using 1
  dsimp only [K]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hq.le,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg C₀.coe_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg C₁.coe_nonneg _),
    ← hCpow C₀ q₀ hq₀, ← hCpow C₁ q₁ hq₁]
  ac_rfl

private theorem marcinkiewiczFull_threshold_of_rpow
    {p r C d α : ℝ} (_hp : 0 < p) (hr : 0 < r) (hC : 0 ≤ C) (hd : 0 < d)
    (hα : 0 < α) (hrp : r - p ≠ 0) (hdpow : d ^ r = C ^ r * (r / p))
    {L : ℝ≥0∞}
    (hL : L ^ r ≤ ENNReal.ofReal (r / p * ((α / d) ^ (r / (r - p))) ^ (r - p))) :
    ENNReal.ofReal C * L ≤ ENNReal.ofReal α := by
  apply (ENNReal.rpow_le_rpow_iff hr).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    ENNReal.ofReal_rpow_of_nonneg hC hr.le, ENNReal.ofReal_rpow_of_pos hα]
  calc
    _ ≤ ENNReal.ofReal (C ^ r) *
        ENNReal.ofReal (r / p * ((α / d) ^ (r / (r - p))) ^ (r - p)) :=
      mul_le_mul_right hL _
    _ = ENNReal.ofReal (α ^ r) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
        ← Real.rpow_mul (div_pos hα hd).le, div_mul_cancel₀ _ hrp,
        Real.div_rpow hα.le hd.le]
      congr 1
      calc
        C ^ r * (r / p * (α ^ r / d ^ r)) = (C ^ r * (r / p)) * (α ^ r / d ^ r) :=
          (mul_assoc _ _ _).symm
        _ = d ^ r * (α ^ r / d ^ r) := by rw [hdpow]
        _ = α ^ r := mul_div_cancel₀ _ (Real.rpow_pos_of_pos hd _).ne'

/-- Folland's Case II threshold eliminates the image of the low part on the unit sphere. -/
theorem marcinkiewiczFull_hA_threshold_bound
    {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p r C d α : ℝ} (hp : 0 < p) (hpr : p < r)
    (hC : 0 ≤ C) (hd : 0 < d) (hα : 0 < α) (hdpow : d ^ r = C ^ r * (r / p))
    (hnorm : eLpNorm f (ENNReal.ofReal p) μ = 1) :
    ENNReal.ofReal C *
      eLpNorm (marcinkiewiczFull_hA ((α / d) ^ (r / (r - p))) f)
        (ENNReal.ofReal r) μ ≤ ENNReal.ofReal α := by
  apply marcinkiewiczFull_threshold_of_rpow hp (hp.trans hpr) hC hd hα
    (sub_pos.mpr hpr).ne' hdpow
  have h := marcinkiewiczFull_hA_rpow_bound hf hp hpr
    (Real.rpow_pos_of_pos (div_pos hα hd) (r / (r - p)))
  simpa only [hnorm, ENNReal.one_rpow, mul_one] using h

/-- Folland's Case III threshold eliminates the image of the high part on the unit sphere. -/
theorem marcinkiewiczFull_gA_threshold_bound
    {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) {p r C d α : ℝ} (hr : 1 ≤ r) (hrp : r < p)
    (hC : 0 ≤ C) (hd : 0 < d) (hα : 0 < α) (hdpow : d ^ r = C ^ r * (r / p))
    (hnorm : eLpNorm f (ENNReal.ofReal p) μ = 1) :
    ENNReal.ofReal C *
      eLpNorm (marcinkiewiczFull_gA ((α / d) ^ (r / (r - p))) f)
        (ENNReal.ofReal r) μ ≤ ENNReal.ofReal α := by
  apply marcinkiewiczFull_threshold_of_rpow (zero_lt_one.trans_le hr |>.trans hrp)
    (zero_lt_one.trans_le hr) hC hd hα (sub_neg.mpr hrp).ne hdpow
  have h := marcinkiewiczFull_gA_rpow_bound hf hr hrp
    (Real.rpow_pos_of_pos (div_pos hα hd) (r / (r - p)))
  simpa only [hnorm, ENNReal.one_rpow, mul_one] using h

end AnalysisBase.Lp
