/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVSliceQuot
import AnalysisBase.BoundedVariation.CylinderTimeSections

/-!
# Estimates for forward time difference quotients

If `u` has the time measure `τ` on the cylinder:

* `AnalysisBase.BoundedVariation.timeQuot_l1_le`: `∫ |D_h u| ≤ |τ|(𝕋ᵈ × (0,T))`, uniformly in `h`.
* `AnalysisBase.BoundedVariation.timeQuot_ge_timeAvg`: if the singular part of `τ` is nonnegative,
  then `D_h u ≥ A_h a` almost everywhere, where `a` is the density of the absolutely continuous
  part and `A_h a (t,x) = h⁻¹ ∫_t^{t+h} a (s,x) ds`.

Both come from the identity of `CylinderTimeSections`: for times `s ≤ t` outside a null set,
`(u(t,·) - u(s,·)) dx` is the spatial marginal of `τ` restricted to `(s,t] × 𝕋ᵈ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Strip

variable {d : ℕ}

/-- A time strip of width `h` moving across a finite measure has integrated mass at most `h`
times the total mass. -/
theorem lintegral_timeStrip_le (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν]
    {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    ∫⁻ t in Ioo a b, ν (Prod.fst ⁻¹' Ioc t (t + h)) ≤ ENNReal.ofReal h * ν univ := by
  let W : Set (ℝ × (ℝ × UnitAddTorus (Fin d))) := {p | p.1 < p.2.1 ∧ p.2.1 ≤ p.1 + h}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_fst.add_const h))
  have e1 : ∀ t : ℝ, Prod.fst ⁻¹' Ioc t (t + h) = Prod.mk t ⁻¹' W := fun t => by
    ext z; simp [W]
  have h1 : ∫⁻ t in Ioo a b, ν (Prod.fst ⁻¹' Ioc t (t + h)) =
      ((volume.restrict (Ioo a b)).prod ν) W := by
    rw [Measure.prod_apply hW]
    exact lintegral_congr fun t => by rw [e1]
  rw [h1, Measure.prod_apply_symm hW]
  calc ∫⁻ z, (volume.restrict (Ioo a b)) ((fun t => (t, z)) ⁻¹' W) ∂ν
      ≤ ∫⁻ z, ENNReal.ofReal h ∂ν := by
        refine lintegral_mono fun z => ?_
        refine (Measure.restrict_apply_le _ _).trans ?_
        have : (fun t => (t, z)) ⁻¹' W = Ico (z.1 - h) z.1 := by
          ext t; simp only [W, mem_preimage, mem_setOf_eq, mem_Ico]
          constructor <;> intro hh' <;> constructor <;> linarith [hh'.1, hh'.2]
        rw [this, Real.volume_Ico]; apply le_of_eq; congr 1; ring
    _ = ENNReal.ofReal h * ν univ := by rw [lintegral_const]

end Strip

section L1

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem measurable_timeStrip (ν : Measure (ℝ × UnitAddTorus (Fin d))) [IsFiniteMeasure ν]
    (h : ℝ) : Measurable fun t : ℝ => ν (Prod.fst ⁻¹' Ioc t (t + h)) := by
  let W : Set (ℝ × (ℝ × UnitAddTorus (Fin d))) := {p | p.1 < p.2.1 ∧ p.2.1 ≤ p.1 + h}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_fst.add_const h))
  have e1 : ∀ t : ℝ, Prod.fst ⁻¹' Ioc t (t + h) = Prod.mk t ⁻¹' W := fun t => by
    ext z; simp [W]
  simp_rw [e1]
  exact measurable_measure_prodMk_left hW

/-- **`L¹` bound for difference quotients.** -/
theorem timeQuot_l1_le (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ) {h : ℝ} (hh : 0 < h) :
    ∫ z, ‖timeQuot T h u z‖ ∂cylinderMeasure d T ≤ (τ.variation univ).toReal := by
  obtain ⟨N, hN, hsec⟩ := section_l1_le hT hu hτ htime
  have hint : Integrable (fun z => ‖timeQuot T h u z‖) (cylinderMeasure d T) :=
    (timeQuot_integrable hu hh).norm
  set ν := τ.variation with hν
  let G : ℝ → ℝ := (Ioo 0 (T - h)).indicator
    (fun t => h⁻¹ * (ν (Prod.fst ⁻¹' Ioc t (t + h))).toReal)
  have hGm : Measurable G :=
    Measurable.indicator ((measurable_timeStrip ν h).ennreal_toReal.const_mul _) measurableSet_Ioo
  have hGb : ∀ t, ‖G t‖ ≤ h⁻¹ * (ν univ).toReal := fun t => by
    unfold G
    by_cases ht : t ∈ Ioo 0 (T - h)
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (subset_univ _))) (by positivity)
    · rw [indicator_of_notMem ht, norm_zero]; positivity
  have hGint : Integrable G (volume.restrict (Ioo 0 T)) :=
    Integrable.of_bound hGm.aestronglyMeasurable _ (Eventually.of_forall hGb)
  have hNc : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := by
    rw [ae_iff]; simpa using hN
  have hNc' : ∀ᵐ t ∂(volume : Measure ℝ), t + h ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    have : {t : ℝ | t + h ∈ N} = (fun t => t + h) ⁻¹' N := rfl
    rw [this, measure_preimage_add_right]; exact hN
  have hF : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∫ x, ‖timeQuot T h u (t, x)‖ ∂torusMeasure d ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hNc,
      ae_restrict_of_ae hNc'] with t ht htN htN'
    by_cases ht2 : t < T - h
    · have hmem : t ∈ Ioo 0 (T - h) := ⟨ht.1, ht2⟩
      have hq : ∀ x, ‖timeQuot T h u (t, x)‖ = h⁻¹ * |u (t + h, x) - u (t, x)| := fun x => by
        have : (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) := ⟨hmem, trivial⟩
        unfold timeQuot
        rw [indicator_of_mem this, Real.norm_eq_abs, abs_div, abs_of_pos hh]
        ring
      simp_rw [hq]
      rw [integral_const_mul]
      have hm2 : t + h ∈ Ioo 0 T := ⟨by linarith [ht.1], by linarith⟩
      unfold G
      rw [indicator_of_mem hmem]
      exact mul_le_mul_of_nonneg_left ((hsec (t + h) hm2 htN').2 t ht htN (by linarith))
        (by positivity)
    · have : ∀ x, ‖timeQuot T h u (t, x)‖ = 0 := fun x => by
        have : (t, x) ∉ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
          fun hh' => ht2 hh'.1.2
        unfold timeQuot; rw [indicator_of_notMem this, norm_zero]
      simp_rw [this]
      simp only [integral_zero]
      unfold G
      have hnm : t ∉ Ioo 0 (T - h) := fun hh' => ht2 hh'.2
      rw [indicator_of_notMem hnm]
  have hProd : ∫ z, ‖timeQuot T h u z‖ ∂cylinderMeasure d T =
      ∫ t in Ioo 0 T, ∫ x, ‖timeQuot T h u (t, x)‖ ∂torusMeasure d := by
    unfold cylinderMeasure at hint ⊢
    exact integral_prod _ hint
  rw [hProd]
  refine (integral_mono_ae hint.integral_prod_left hGint hF).trans ?_
  have hGsub : (∫ t in Ioo 0 T, G t) = ∫ t in Ioo 0 (T - h),
      h⁻¹ * (ν (Prod.fst ⁻¹' Ioc t (t + h))).toReal := by
    unfold G
    rw [setIntegral_indicator measurableSet_Ioo]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨a, b⟩, c, e⟩; exact ⟨a, e⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by linarith⟩, a, b⟩
  rw [hGsub, integral_const_mul]
  have hlin : ∫ t in Ioo 0 (T - h), (ν (Prod.fst ⁻¹' Ioc t (t + h))).toReal =
      (∫⁻ t in Ioo 0 (T - h), ν (Prod.fst ⁻¹' Ioc t (t + h))).toReal := by
    refine integral_toReal (measurable_timeStrip ν h).aemeasurable ?_
    exact Eventually.of_forall fun t => measure_lt_top _ _
  rw [hlin]
  have hbd := lintegral_timeStrip_le ν hh 0 (T - h)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hbd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le] at h2
  calc h⁻¹ * (∫⁻ t in Ioo 0 (T - h), ν (Prod.fst ⁻¹' Ioc t (t + h))).toReal
      ≤ h⁻¹ * (h * (ν univ).toReal) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (ν univ).toReal := by field_simp

end L1

end

end AnalysisBase.BoundedVariation
