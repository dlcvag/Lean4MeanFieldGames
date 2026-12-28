/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVSliceAvg

/-!
# A lower bound for forward time difference quotients

If the weak time derivative `τ` of `u` on the cylinder has nonnegative singular part, then
`D_h u ≥ A_h a` almost everywhere, where `a` is the density of the absolutely continuous part of
`τ` and `A_h a` the forward time average of `a`
(`AnalysisBase.BoundedVariation.timeQuot_ge_timeAvg`). The inequality `τ ≥ a dz` is the only
property of `τ` that is used, and it is integrated against the identity of `section_measure_eq`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Rect

variable {d : ℕ} {T : ℝ}

/-- The integral of `a` over a strip `(t, t + h] × B` is the integral over `B` of the forward
window integrals. -/
theorem setIntegral_strip_eq {a : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (cylinderMeasure d T)) {t h : ℝ} (ht : 0 < t) (hth : t + h < T)
    (hh : 0 < h) {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) :
    ∫ z in Ioc t (t + h) ×ˢ B, a z ∂cylinderMeasure d T =
      ∫ x in B, (∫ r in Ioc 0 h, a (t + r, x)) ∂torusMeasure d := by
  have hsub : Ioc t (t + h) ⊆ Ioo 0 T := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hμ : (cylinderMeasure d T).restrict (Ioc t (t + h) ×ˢ B) =
      (volume.restrict (Ioc t (t + h))).prod ((torusMeasure d).restrict B) := by
    unfold cylinderMeasure
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have hint : Integrable a
      ((volume.restrict (Ioc t (t + h))).prod ((torusMeasure d).restrict B)) := by
    rw [← hμ]; exact ha.restrict
  have e1 : ∫ z in Ioc t (t + h) ×ˢ B, a z ∂cylinderMeasure d T =
      ∫ z, a z ∂((volume.restrict (Ioc t (t + h))).prod ((torusMeasure d).restrict B)) := by
    rw [← hμ]
  rw [e1, integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : ∫ r in Ioc 0 h, a (t + r, x) = ∫ s in Ioc t (t + h), a (s, x) := by
    have := intervalIntegral.integral_comp_add_left (fun s => a (s, x)) t (a := 0) (b := h)
    rw [intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_of_le (by linarith)] at this
    simpa using this
  simp only [h2]

theorem integral_window_eq (a : ℝ × UnitAddTorus (Fin d) → ℝ) (t h : ℝ) (hh : 0 < h)
    (x : UnitAddTorus (Fin d)) :
    ∫ r in Ioc 0 h, a (t + r, x) = ∫ s in Ioc t (t + h), a (s, x) := by
  have := intervalIntegral.integral_comp_add_left (fun s => a (s, x)) t (a := 0) (b := h)
  rw [intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_of_le (by linarith)] at this
  simpa using this

/-- The forward window integrals of an integrable function are integrable in `x`. -/
theorem integrable_window {a : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (cylinderMeasure d T)) {t h : ℝ} (ht : 0 < t) (hth : t + h < T)
    (hh : 0 < h) : Integrable (fun x => ∫ r in Ioc 0 h, a (t + r, x)) (torusMeasure d) := by
  have hsub : Ioc t (t + h) ⊆ Ioo 0 T := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hμ : (cylinderMeasure d T).restrict
      (Ioc t (t + h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) =
      (volume.restrict (Ioc t (t + h))).prod (torusMeasure d) := by
    unfold cylinderMeasure
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub, Measure.restrict_univ]
  have hint : Integrable a ((volume.restrict (Ioc t (t + h))).prod (torusMeasure d)) := by
    rw [← hμ]; exact ha.restrict
  have := hint.integral_prod_right
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_window_eq a t h hh x]

end Rect

section Fiber

variable {d : ℕ} {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- On a time fibre the window integral of `a` is at most the increment of `u`. -/
theorem window_le_increment (hT : 0 < T)
    (hsing : ∀ A, MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {N : Set ℝ}
    (hsec : ∀ t ∈ Ioo 0 T, t ∉ N →
      Integrable (fun x => u (t, x)) (torusMeasure d) ∧
      ∀ s ∈ Ioo 0 T, s ∉ N → s ≤ t →
        (torusMeasure d).withDensityᵥ (fun x => u (t, x) - u (s, x)) =
          (τ.restrict (Prod.fst ⁻¹' Ioc s t)).map Prod.snd)
    {t h : ℝ} (ht : 0 < t) (hth : t + h < T) (hh : 0 < h) (htN : t ∉ N) (hthN : t + h ∉ N)
    {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) :
    ∫ x in B, (∫ r in Ioc 0 h, τ.rnDeriv (cylinderMeasure d T) (t + r, x)) ∂torusMeasure d ≤
      ∫ x in B, (u (t + h, x) - u (t, x)) ∂torusMeasure d := by
  have hm2 : t + h ∈ Ioo 0 T := ⟨by linarith, hth⟩
  have hm1 : t ∈ Ioo 0 T := ⟨ht, by linarith⟩
  obtain ⟨hi2, hrest⟩ := hsec (t + h) hm2 hthN
  have hi1 := (hsec t hm1 htN).1
  have heq := hrest t hm1 htN (by linarith)
  have hai : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    SignedMeasure.integrable_rnDeriv τ _
  have hR : MeasurableSet (Ioc t (t + h) ×ˢ B) := measurableSet_Ioc.prod hB
  have e1 : ∫ x in B, (u (t + h, x) - u (t, x)) ∂torusMeasure d =
      τ (Ioc t (t + h) ×ˢ B) := by
    have h1 := congrArg (fun m => m B) heq
    have hΔ : Integrable (fun x => u (t + h, x) - u (t, x)) (torusMeasure d) := hi2.sub hi1
    rw [withDensityᵥ_apply hΔ hB, VectorMeasure.map_apply _ measurable_snd hB,
      VectorMeasure.restrict_apply τ (measurable_fst measurableSet_Ioc) (measurable_snd hB)] at h1
    rw [h1]
    congr 1
    ext z
    simp [and_comm]
  have e2 : τ (Ioc t (t + h) ×ˢ B) =
      τ.singularPart (cylinderMeasure d T) (Ioc t (t + h) ×ˢ B) +
        ∫ z in Ioc t (t + h) ×ˢ B, τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T := by
    have := congrArg (fun m => m (Ioc t (t + h) ×ˢ B))
      (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := cylinderMeasure d T))
    simp only [add_apply] at this
    rw [← this, withDensityᵥ_apply hai hR]
  rw [e1, e2, ← setIntegral_strip_eq hai ht hth hh hB]
  exact le_add_of_nonneg_left (hsing _ hR)

/-- **Lower bound for forward difference quotients.** If `τ ≥ a dz`, then `D_h u ≥ A_h a` almost
everywhere, where `a = dτ^{ac}/dz`. -/
theorem timeQuot_ge_timeAvg (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T u τ)
    (hsing : ∀ A, MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z ∂cylinderMeasure d T,
      timeAvg T h (τ.rnDeriv (cylinderMeasure d T)) z ≤ timeQuot T h u z := by
  set a := τ.rnDeriv (cylinderMeasure d T) with ha_def
  have hai : Integrable a (cylinderMeasure d T) := SignedMeasure.integrable_rnDeriv τ _
  have ham : Measurable a := SignedMeasure.measurable_rnDeriv τ _
  obtain ⟨N, hN, hsec⟩ := section_measure_eq hT hu hτ htime
  have hNc : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := by
    rw [ae_iff]; simpa using hN
  have hNc' : ∀ᵐ t ∂(volume : Measure ℝ), t + h ∉ N := by
    rw [ae_iff]
    simp only [not_not]
    have : {t : ℝ | t + h ∈ N} = (fun t => t + h) ⁻¹' N := rfl
    rw [this, measure_preimage_add_right]; exact hN
  have hf : Integrable (fun z => timeQuot T h u z - timeAvg T h a z) (cylinderMeasure d T) :=
    (timeQuot_integrable hu hh).sub (integrable_timeAvg hT hai ham hh)
  have key : 0 ≤ᵐ[cylinderMeasure d T] (fun z => timeQuot T h u z - timeAvg T h a z) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hf fun E hE _ => ?_
    rw [← integral_indicator hE]
    have hfi : Integrable (E.indicator fun z => timeQuot T h u z - timeAvg T h a z)
        (cylinderMeasure d T) := hf.indicator hE
    have hprod : ∫ z, E.indicator (fun z => timeQuot T h u z - timeAvg T h a z) z
        ∂cylinderMeasure d T = ∫ t in Ioo 0 T,
          ∫ x, E.indicator (fun z => timeQuot T h u z - timeAvg T h a z) (t, x)
            ∂torusMeasure d := by
      unfold cylinderMeasure at hfi ⊢
      exact integral_prod _ hfi
    rw [hprod]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hNc,
      ae_restrict_of_ae hNc'] with t ht htN htN'
    by_cases ht2 : t < T - h
    · have hEt : MeasurableSet (Prod.mk t ⁻¹' E) := measurable_prodMk_left hE
      have hmem : ∀ x, (t, x) ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
        fun x => ⟨⟨ht.1, ht2⟩, trivial⟩
      have hfx : ∀ x, timeQuot T h u (t, x) - timeAvg T h a (t, x) =
          h⁻¹ * ((u (t + h, x) - u (t, x)) - ∫ r in Ioc 0 h, a (t + r, x)) := fun x => by
        unfold timeQuot timeAvg
        rw [indicator_of_mem (hmem x), indicator_of_mem (hmem x)]
        simp only
        field_simp
      have hind : ∀ x, E.indicator (fun z => timeQuot T h u z - timeAvg T h a z) (t, x) =
          (Prod.mk t ⁻¹' E).indicator (fun x => h⁻¹ * ((u (t + h, x) - u (t, x)) -
            ∫ r in Ioc 0 h, a (t + r, x))) x := fun x => by
        by_cases hx : (t, x) ∈ E
        · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ Prod.mk t ⁻¹' E from hx), hfx]
        · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ Prod.mk t ⁻¹' E from hx)]
      simp_rw [hind]
      rw [integral_indicator hEt]
      have hm2 : t + h ∈ Ioo 0 T := ⟨by linarith [ht.1], by linarith⟩
      have hm1 : t ∈ Ioo 0 T := ⟨ht.1, by linarith⟩
      have hi2 := (hsec (t + h) hm2 htN').1
      have hi1 := (hsec t hm1 htN).1
      have hwin := integrable_window hai ht.1 (by linarith) hh
      have hle := window_le_increment hT hsing hsec ht.1 (by linarith) hh htN htN' hEt
      have hΔ : Integrable (fun x => u (t + h, x) - u (t, x)) (torusMeasure d) := hi2.sub hi1
      rw [integral_const_mul, integral_sub hΔ.integrableOn hwin.integrableOn]
      exact mul_nonneg (inv_nonneg.mpr hh.le) (by linarith)
    · have hzero : ∀ x, E.indicator (fun z => timeQuot T h u z - timeAvg T h a z) (t, x) = 0 :=
        fun x => by
        have hn : (t, x) ∉ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
          fun hh' => ht2 hh'.1.2
        by_cases hx : (t, x) ∈ E
        · rw [indicator_of_mem hx]
          unfold timeQuot timeAvg
          rw [indicator_of_notMem hn, indicator_of_notMem hn, sub_zero]
        · rw [indicator_of_notMem hx]
      simp_rw [hzero]
      simp
  filter_upwards [key] with z hz
  exact sub_nonneg.mp hz

end Fiber

end

end AnalysisBase.BoundedVariation
