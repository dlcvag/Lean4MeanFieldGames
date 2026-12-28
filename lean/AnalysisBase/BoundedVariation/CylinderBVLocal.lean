/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVLocalStrip

/-!
# Locality of the absolutely continuous time derivative for nonnegative functions

If `f ≥ 0` has a weak time derivative `τ` (a finite signed measure) on the cylinder and `f = 0`
almost everywhere on a measurable set `A`, then the density `a` of the absolutely continuous part
of `τ` vanishes almost everywhere on `A`
(`AnalysisBase.BoundedVariation.rnDeriv_eq_zero_of_nonneg`).

The proof avoids approximate differentiability. On a compact `K ⊆ A` off the singular support,
`D_h f ≥ 0` (forward quotient, since `f(z) = 0` and `f ≥ 0`) and `D_h f ≤ 0` on `K - h e_t`
(backward quotient). The strip identity `integral_timeQuot_eq` writes
`∫_E D_h f = ∫_E A_h a + h⁻¹ ∫ᵛ w_E dτ^s`, where the singular term is bounded by
`|τ^s|(h-neighbourhood of K) → |τ^s|(K) = 0`, and `∫_E A_h a → ∫_K a` for `E = K` and
`E = K - h e_t`. Hence `∫_K a = 0` for every such `K`, and inner regularity gives `a = 0` a.e. on
`A`. This is the replacement of the Calderon-Zygmund argument for the locality used in
`hjb-sub-under-value` of Gomes and Üçer.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Shift

variable {d : ℕ} {T : ℝ}

/-- A property that holds almost everywhere on the cylinder holds, at the translate `z + h e_t`,
for almost every `z` with `t ∈ (0, T - h)`. -/
theorem ae_comp_timeShift {P : ℝ × UnitAddTorus (Fin d) → Prop}
    (hP : ∀ᵐ w ∂cylinderMeasure d T, P w) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z ∂cylinderMeasure d T, z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d))) →
      P (z.1 + h, z.2) := by
  have hmp := timeShift_measurePreserving d h
  have hS' : MeasurableSet (Ioo (0 + h) (T - h + h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have h1 : ∀ᵐ w ∂(bulkMeasure d).restrict (Ioo (0 + h) (T - h + h) ×ˢ
      (univ : Set (UnitAddTorus (Fin d)))), P w := by
    rw [cylinderMeasure_eq_restrict] at hP
    refine ae_restrict_of_ae_restrict_of_subset ?_ hP
    exact prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl
  have hq := (hmp.restrict_preimage_emb (timeShiftEquiv d h).measurableEmbedding
    (Ioo (0 + h) (T - h + h) ×ˢ (univ : Set (UnitAddTorus (Fin d))))).quasiMeasurePreserving
  have h2 := hq.ae h1
  rw [timeShift_preimage_Ioo] at h2
  have hSh : MeasurableSet (Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  rw [cylinderMeasure_eq_restrict]
  refine ae_restrict_of_ae ?_
  exact (ae_restrict_iff' hSh).mp h2

/-- Forward quotients are nonnegative on a set where the function vanishes. -/
theorem timeQuot_nonneg_ae {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) {K : Set (ℝ × UnitAddTorus (Fin d))}
    (hfK : ∀ᵐ z ∂cylinderMeasure d T, z ∈ K → f z = 0) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z ∂cylinderMeasure d T, z ∈ K → 0 ≤ timeQuot T h f z := by
  filter_upwards [ae_comp_timeShift hf0 hh, hfK] with z h1 h2 hzK
  unfold timeQuot
  by_cases hz : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))
  · rw [indicator_of_mem hz, h2 hzK, sub_zero]
    exact div_nonneg (h1 hz) hh.le
  · rw [indicator_of_notMem hz]

/-- Backward quotients are nonpositive at points whose forward translate lies in a set where the
function vanishes. -/
theorem timeQuot_nonpos_ae {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) {K : Set (ℝ × UnitAddTorus (Fin d))}
    (hfK : ∀ᵐ w ∂cylinderMeasure d T, w ∈ K → f w = 0) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z ∂cylinderMeasure d T, (z.1 + h, z.2) ∈ K → timeQuot T h f z ≤ 0 := by
  filter_upwards [ae_comp_timeShift hfK hh, hf0] with z h1 h2 hzK
  unfold timeQuot
  by_cases hz : z ∈ Ioo 0 (T - h) ×ˢ (univ : Set (UnitAddTorus (Fin d)))
  · rw [indicator_of_mem hz, h1 hz hzK, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h2) hh.le
  · rw [indicator_of_notMem hz]

/-- **The singular term of the strip identity.** If the strip weight is supported in a measurable
set `F`, then `|∫ᵛ w dσ| ≤ h |σ|(F)`. -/
theorem abs_integral_stripWeight_le (T h : ℝ) (hh : 0 ≤ h)
    (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) {E : Set (ℝ × UnitAddTorus (Fin d))}
    {F : Set (ℝ × UnitAddTorus (Fin d))} (hF : MeasurableSet F)
    (hsupp : ∀ z, stripWeight T h E z ≠ 0 → z ∈ F) :
    |∫ᵛ z, stripWeight T h E z ∂•σ| ≤ h * (σ.variation F).toReal := by
  have hw : stripWeight T h E = F.indicator (stripWeight T h E) := by
    funext z
    by_cases hz : z ∈ F
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_contra hne
      exact hz (hsupp z hne)
  conv_lhs => rw [hw]
  rw [VectorMeasure.integral_indicator hF]
  have hb : ∀ᵐ z ∂(σ.restrict F).variation, ‖stripWeight T h E z‖ ≤ h :=
    Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (stripWeight_nonneg T h E z)]; exact stripWeight_le T h hh E z
  have h1 : ‖∫ᵛ z, stripWeight T h E z ∂[ContinuousLinearMap.lsmul ℝ ℝ; σ.restrict F]‖ ≤
      h * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        (σ.restrict F).variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const hb
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : (σ.restrict F).variation.real univ = (σ.variation F).toReal := by
    rw [VectorMeasure.variation_restrict hF, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [h3] at h1
  rw [← Real.norm_eq_abs]
  refine h1.trans ?_
  have h4 : 0 ≤ (σ.variation F).toReal := ENNReal.toReal_nonneg
  calc h * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (σ.variation F).toReal
      ≤ h * 1 * (σ.variation F).toReal := by gcongr
    _ = h * (σ.variation F).toReal := by ring

theorem stripWeight_support_cthickening (T h : ℝ) (hh : 0 ≤ h) (K : Set (ℝ × UnitAddTorus (Fin d)))
    (z : ℝ × UnitAddTorus (Fin d)) (hz : stripWeight T h K z ≠ 0) :
    z ∈ Metric.cthickening h K := by
  obtain ⟨t, ht1, ht2, htK⟩ := stripWeight_pos_dist T h K z hz
  refine Metric.mem_cthickening_of_dist_le z (t, z.2) h K htK ?_
  rw [Prod.dist_eq]
  simp only [Real.dist_eq, dist_self]
  rw [max_eq_left (abs_nonneg _), abs_le]
  constructor <;> linarith

theorem stripWeight_support_cthickening_shift (T h : ℝ) (hh : 0 ≤ h)
    (K : Set (ℝ × UnitAddTorus (Fin d))) (z : ℝ × UnitAddTorus (Fin d))
    (hz : stripWeight T h {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K} z ≠ 0) :
    z ∈ Metric.cthickening h K := by
  obtain ⟨t, ht1, ht2, htK⟩ := stripWeight_pos_dist T h _ z hz
  refine Metric.mem_cthickening_of_dist_le z (t + h, z.2) h K htK ?_
  rw [Prod.dist_eq]
  simp only [Real.dist_eq, dist_self]
  rw [max_eq_left (abs_nonneg _), abs_le]
  constructor <;> linarith

/-- The `|τ^s|`-mass of the `h`-neighbourhood of a compact `τ^s`-null set tends to zero. -/
theorem tendsto_variation_cthickening (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    {K : Set (ℝ × UnitAddTorus (Fin d))} (hK : IsCompact K) (hσK : σ.variation K = 0) :
    Tendsto (fun h : ℝ => (σ.variation (Metric.cthickening h K)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_measure_cthickening_of_isCompact (μ := σ.variation) hK
  rw [hσK] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h3 : Tendsto (fun h : ℝ => (σ.variation (Metric.cthickening h K)).toReal) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using h2
  exact h3.mono_left nhdsWithin_le_nhds

end Shift

section Limits

variable {d : ℕ} {T : ℝ}

theorem tendsto_setIntegral_timeAvg (hT : 0 < T) {a : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (cylinderMeasure d T)) (ham : Measurable a)
    {E : Set (ℝ × UnitAddTorus (Fin d))} (hE : MeasurableSet E) :
    Tendsto (fun h => ∫ z in E, timeAvg T h a z ∂cylinderMeasure d T) (𝓝[>] 0)
      (𝓝 (∫ z in E, a z ∂cylinderMeasure d T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) ?_
    (tendsto_timeAvg_L1 hT ha ham)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  have iA := integrable_timeAvg hT ha ham hh0
  rw [← integral_sub iA.integrableOn ha.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral (iA.sub ha).norm (Eventually.of_forall fun z => norm_nonneg _)

/-- Shifting the set backwards in time does not change the limit of the integral. -/
theorem tendsto_setIntegral_shift {a : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (cylinderMeasure d T)) {K : Set (ℝ × UnitAddTorus (Fin d))}
    (hK : MeasurableSet K) (hKS : K ⊆ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :
    Tendsto (fun h : ℝ => ∫ z in {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K}, a z
      ∂cylinderMeasure d T) (𝓝[>] 0) (𝓝 (∫ z in K, a z ∂cylinderMeasure d T)) := by
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  set G : ℝ × UnitAddTorus (Fin d) → ℝ :=
    (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))).indicator a with hG
  have hGi : Integrable G (bulkMeasure d) :=
    (integrable_indicator_iff hSm).mpr (by rwa [IntegrableOn, ← cylinderMeasure_eq_restrict])
  have e1 : ∫ z in K, a z ∂cylinderMeasure d T = ∫ z, K.indicator G z ∂bulkMeasure d := by
    rw [cylinderMeasure_eq_restrict, Measure.restrict_restrict hK, inter_eq_left.mpr hKS,
      ← integral_indicator hK]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, indicator_of_mem hz, hG, indicator_of_mem (hKS hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have e2 : ∀ h : ℝ, ∫ z in {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K}, a z
      ∂cylinderMeasure d T = ∫ z, K.indicator (fun w => G (w.1 + -h, w.2)) z ∂bulkMeasure d := by
    intro h
    have hEh : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K} :=
      (timeShiftEquiv d h).measurable hK
    rw [cylinderMeasure_eq_restrict, Measure.restrict_restrict hEh, ← integral_indicator
      (hEh.inter hSm)]
    have := (timeShift_measurePreserving d h).integral_comp'
      (fun w => K.indicator (fun w => G (w.1 + -h, w.2)) w)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    set Eh : Set (ℝ × UnitAddTorus (Fin d)) := {z | (z.1 + h, z.2) ∈ K} with hEh_def
    beta_reduce
    by_cases hz : (z.1 + h, z.2) ∈ K
    · have hzE : z ∈ Eh := hz
      by_cases hzS : z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))
      · have hzI : z ∈ Eh ∩ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := ⟨hzE, hzS⟩
        have e : ((z.1 + h, z.2).1 + -h, (z.1 + h, z.2).2) = z := by
          refine Prod.ext ?_ rfl
          simp
        rw [indicator_of_mem hzI, timeShiftEquiv_apply, indicator_of_mem hz, hG, e,
          indicator_of_mem hzS]
      · have hzI : z ∉ Eh ∩ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
          fun hh => hzS hh.2
        have e : ((z.1 + h, z.2).1 + -h, (z.1 + h, z.2).2) = z := by
          refine Prod.ext ?_ rfl
          simp
        rw [indicator_of_notMem hzI, timeShiftEquiv_apply, indicator_of_mem hz, hG, e,
          indicator_of_notMem hzS]
    · have hzI : z ∉ Eh ∩ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := fun hh => hz hh.1
      rw [indicator_of_notMem hzI, timeShiftEquiv_apply, indicator_of_notMem hz]
  simp_rw [e2, e1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hω := tendsto_timeTranslate_L1 hGi
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero (fun h => norm_nonneg _) (fun h => ?_) (hω.comp hneg)
  have hi1 : Integrable (fun z => K.indicator (fun w => G (w.1 + -h, w.2)) z) (bulkMeasure d) :=
    ((timeShift_measurePreserving d (-h)).integrable_comp_of_integrable hGi).indicator hK
  have hi2 : Integrable (K.indicator G) (bulkMeasure d) := hGi.indicator hK
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi3 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => ‖G (z.1 + -h, z.2) - G z‖)
      (bulkMeasure d) := (((timeShift_measurePreserving d (-h)).integrable_comp_of_integrable
        hGi).sub hGi).norm
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hi3
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

theorem tendsto_setIntegral_timeAvg_shift (hT : 0 < T) {a : ℝ × UnitAddTorus (Fin d) → ℝ}
    (ha : Integrable a (cylinderMeasure d T)) (ham : Measurable a)
    {K : Set (ℝ × UnitAddTorus (Fin d))} (hK : MeasurableSet K)
    (hKS : K ⊆ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :
    Tendsto (fun h : ℝ => ∫ z in {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K},
      timeAvg T h a z ∂cylinderMeasure d T) (𝓝[>] 0) (𝓝 (∫ z in K, a z ∂cylinderMeasure d T)) := by
  have h1 := tendsto_setIntegral_shift ha hK hKS
  have h2 : Tendsto (fun h : ℝ => ∫ z in {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K},
      (timeAvg T h a z - a z) ∂cylinderMeasure d T) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_timeAvg_L1 hT ha ham)
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    have iA := integrable_timeAvg hT ha ham hh0
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_le_integral (iA.sub ha).norm (Eventually.of_forall fun z => norm_nonneg _)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  have hEh : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K} :=
    (timeShiftEquiv d h).measurable hK
  have iA := integrable_timeAvg hT ha ham hh0
  have hi1 : Integrable (fun z => timeAvg T h a z - a z) (cylinderMeasure d T) := iA.sub ha
  rw [← integral_add ha.integrableOn hi1.integrableOn]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp

end Limits

section Main

variable {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- **The mean of the density over a compact set where `f` vanishes is zero.** -/
theorem integral_rnDeriv_eq_zero_of_compact (hT : 0 < T) (hf : Integrable f (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T f τ) (hf0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z)
    {A : Set (ℝ × UnitAddTorus (Fin d))}
    (hfA : ∀ᵐ z ∂cylinderMeasure d T, z ∈ A → f z = 0)
    {K : Set (ℝ × UnitAddTorus (Fin d))} (hK : IsCompact K) (hKA : K ⊆ A)
    (hKS : K ⊆ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))
    (hσK : ∀ B : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet B → B ⊆ K →
      τ.singularPart (cylinderMeasure d T) B = 0) :
    ∫ z in K, τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T = 0 := by
  set μ := cylinderMeasure d T with hμ
  set σ := τ.singularPart μ with hσ
  have hai : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have ham : Measurable (τ.rnDeriv μ) := SignedMeasure.measurable_rnDeriv τ μ
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hσvar : σ.variation K = 0 :=
    (VectorMeasure.variation_apply_eq_zero hKm).mpr fun B hB hBm => hσK B hBm hB
  have hfK : ∀ᵐ z ∂μ, z ∈ K → f z = 0 := hfA.mono fun z hz hzK => hz (hKA hzK)
  have hsing_bound : ∀ (E : Set (ℝ × UnitAddTorus (Fin d))) (h : ℝ), 0 < h →
      (∀ z, stripWeight T h E z ≠ 0 → z ∈ Metric.cthickening h K) →
      ‖h⁻¹ * ∫ᵛ z, stripWeight T h E z ∂•σ‖ ≤ (σ.variation (Metric.cthickening h K)).toReal :=
    fun E h hh hsupp => by
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), Real.norm_eq_abs]
    calc h⁻¹ * |∫ᵛ z, stripWeight T h E z ∂•σ|
        ≤ h⁻¹ * (h * (σ.variation (Metric.cthickening h K)).toReal) :=
          mul_le_mul_of_nonneg_left (abs_integral_stripWeight_le T h hh.le σ
            Metric.isClosed_cthickening.measurableSet hsupp) (inv_nonneg.mpr hh.le)
      _ = (σ.variation (Metric.cthickening h K)).toReal := by field_simp
  have hvar := tendsto_variation_cthickening σ hK hσvar
  -- forward quotient
  have hfwd : 0 ≤ ∫ z in K, τ.rnDeriv μ z ∂μ := by
    have hsing : Tendsto (fun h : ℝ => h⁻¹ * ∫ᵛ z, stripWeight T h K z ∂•σ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hvar
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact hsing_bound K h hh (stripWeight_support_cthickening T h (le_of_lt hh) K)
    have hlim := (tendsto_setIntegral_timeAvg hT hai ham hKm).add hsing
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    rw [← integral_timeQuot_eq hT hf hτ htime hKm hh0]
    refine integral_nonneg_of_ae ?_
    exact (ae_restrict_iff' hKm).mpr ((timeQuot_nonneg_ae hf0 hfK hh0))
  -- backward quotient
  have hbwd : ∫ z in K, τ.rnDeriv μ z ∂μ ≤ 0 := by
    have hsing : Tendsto (fun h : ℝ => h⁻¹ * ∫ᵛ z, stripWeight T h
        {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K} z ∂•σ) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hvar
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact hsing_bound _ h hh (stripWeight_support_cthickening_shift T h (le_of_lt hh) K)
    have hlim := (tendsto_setIntegral_timeAvg_shift hT hai ham hKm hKS).add hsing
    rw [add_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    have hEh : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | (z.1 + h, z.2) ∈ K} :=
      (timeShiftEquiv d h).measurable hKm
    rw [← integral_timeQuot_eq hT hf hτ htime hEh hh0]
    refine integral_nonpos_of_ae ?_
    exact (ae_restrict_iff' hEh).mpr ((timeQuot_nonpos_ae hf0 hfK hh0).mono fun z hz hzE => hz hzE)
  exact le_antisymm hbwd hfwd

/-- **Locality of the absolutely continuous time derivative, nonnegative case.** If `f ≥ 0` and
`f = 0` almost everywhere on a measurable set `A`, then the density of the absolutely continuous
part of the weak time derivative vanishes almost everywhere on `A`. -/
theorem rnDeriv_eq_zero_of_nonneg (hT : 0 < T) (hf : Integrable f (cylinderMeasure d T))
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    (htime : TimeIdentity d T f τ) (hf0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A)
    (hfA : ∀ᵐ z ∂cylinderMeasure d T, z ∈ A → f z = 0) :
    ∀ᵐ z ∂cylinderMeasure d T, z ∈ A → τ.rnDeriv (cylinderMeasure d T) z = 0 := by
  set μ := cylinderMeasure d T with hμ
  haveI hreg : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨s, hsm, hs0, hsμ⟩ := SignedMeasure.mutuallySingular_singularPart τ μ
  have hμsc : μ sᶜ = 0 := by
    have := hsμ sᶜ subset_rfl
    rwa [Measure.toENNRealVectorMeasure_apply_measurable hsm.compl] at this
  have hai : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ μ
  have ham : Measurable (τ.rnDeriv μ) := SignedMeasure.measurable_rnDeriv τ μ
  have hSm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hS_ae : ∀ᵐ z ∂μ, z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := by
    rw [hμ, cylinderMeasure_eq_restrict]; exact ae_restrict_mem hSm
  have hs_ae : ∀ᵐ z ∂μ, z ∈ s := by
    have := measure_eq_zero_iff_ae_notMem.mp hμsc
    filter_upwards [this] with z hz
    exact not_not.mp hz
  -- the mean of the density over compact sets
  have hzero : ∀ K : Set (ℝ × UnitAddTorus (Fin d)), IsCompact K → K ⊆ A → K ⊆ s →
      K ⊆ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) →
      ∫ z in K, τ.rnDeriv μ z ∂μ = 0 := fun K hK hKA hKs hKS =>
    integral_rnDeriv_eq_zero_of_compact hT hf hτ htime hf0 hfA hK hKA hKS
      (fun B _ hB => hs0 B (hB.trans hKs))
  have aux : ∀ g : ℝ × UnitAddTorus (Fin d) → ℝ, Measurable g → Integrable g μ →
      (∀ K : Set (ℝ × UnitAddTorus (Fin d)), IsCompact K → K ⊆ A → K ⊆ s →
        K ⊆ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) → ∫ z in K, g z ∂μ = 0) →
      μ {z | z ∈ A ∧ z ∈ s ∧ z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) ∧ 0 < g z} = 0 := by
    intro g hgm hgi hg0
    by_contra hne
    have hPm : MeasurableSet {z | z ∈ A ∧ z ∈ s ∧
        z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) ∧ 0 < g z} :=
      hA.inter (hsm.inter (hSm.inter (measurableSet_lt measurable_const hgm)))
    obtain ⟨K, hKP, hKc, hKpos⟩ := hPm.exists_lt_isCompact (pos_iff_ne_zero.mpr hne)
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    have h1 := hg0 K hKc (fun z hz => (hKP hz).1) (fun z hz => (hKP hz).2.1)
      (fun z hz => (hKP hz).2.2.1)
    have h2 : 0 < ∫ z in K, g z ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le hKpos (measure_mono ?_)
        intro z hz
        exact ⟨ne_of_gt (hKP hz).2.2.2, hz⟩
      · exact (ae_restrict_iff' hKm).mpr (Eventually.of_forall fun z hz => (hKP hz).2.2.2.le)
      · exact hgi.integrableOn
    linarith
  have hpos := aux (τ.rnDeriv μ) ham hai hzero
  have hneg := aux (fun z => -τ.rnDeriv μ z) ham.neg hai.neg (fun K hK hKA hKs hKS => by
    rw [integral_neg, hzero K hK hKA hKs hKS, neg_zero])
  have hpos' := measure_eq_zero_iff_ae_notMem.mp hpos
  have hneg' := measure_eq_zero_iff_ae_notMem.mp hneg
  filter_upwards [hS_ae, hs_ae, hpos', hneg'] with z hzS hzs hp hn hzA
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hn ⟨hzA, hzs, hzS, by simpa using hlt⟩
  · exact hp ⟨hzA, hzs, hzS, hgt⟩

end Main

end

end AnalysisBase.BoundedVariation
