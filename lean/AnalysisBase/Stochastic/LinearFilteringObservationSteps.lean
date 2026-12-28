/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.LinearFilteringGaussian
import AnalysisBase.Stochastic.LinearFilteringObservationIntegral

/-! # Linearity of the integral against the observations, and its value on steps

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.4. In the linear filtering
problem, the integral `∫_0^T f dZ = ∫_0^T f G X dt + ∫_0^T f D dV`
(`AnalysisBase.Stochastic.observationIntegral`) is linear in the deterministic `f ∈ L²[0, T]`, up to
`P`-null sets, and on the indicator of `[0, b)`, `b ≤ T`, it is the observation `Z_b`.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.observationIntegral_add` and
  `AnalysisBase.Stochastic.IsLinearFilteringProblem.observationIntegral_const_mul`: linearity.
* `AnalysisBase.Stochastic.IsLinearFilteringProblem.observationIntegral_indicator_Iio_ae_eq`:
  `∫_0^T 1_{[0, b)} dZ = Z_b`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### Time integrals on `[0, T]` -/

/-- Almost every time of `timeVolume S T` lies in `[S, T]`. -/
private lemma ae_mem_Icc_timeVolume_obs (S T : ℝ≥0) : ∀ᵐ t ∂(timeVolume S T), t ∈ Icc S T :=
  ae_restrict_mem measurableSet_Icc

/-- Lebesgue measure on the time axis `ℝ≥0` has no atoms. -/
private lemma comap_volume_singleton_obs (b : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) volume {b} = 0 := by
  rw [measurableEmbedding_coe_nnreal'.comap_apply, image_singleton]
  exact measure_singleton _

/-- Almost every time of `timeVolume S T` lies in `[S, T)`: the measure lives on `[S, T]`, and the
end point `T` is Lebesgue-null. -/
private lemma ae_mem_Ico_timeVolume_obs (S T : ℝ≥0) : ∀ᵐ t ∂(timeVolume S T), t ∈ Ico S T := by
  have h2 : ∀ᵐ t ∂(timeVolume S T), t ≠ T := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact comap_volume_singleton_obs T
  filter_upwards [ae_mem_Icc_timeVolume_obs S T, h2] with t ht1 ht2
  exact ⟨ht1.1, lt_of_le_of_ne ht1.2 ht2⟩

/-- Restricting `timeVolume 0 T` to `[0, b)`, for `b ≤ T`, gives `timeVolume 0 b`. -/
private lemma timeVolume_restrict_Iio_obs {b T : ℝ≥0} (hb : b ≤ T) :
    (timeVolume 0 T).restrict (Iio b) = timeVolume 0 b := by
  unfold timeVolume
  rw [Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio b ∩ Icc 0 T = Ico 0 b := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico, zero_le, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le.trans hb⟩⟩
  rw [hset]
  exact Measure.restrict_congr_set (Ico_ae_eq_Icc' (comap_volume_singleton_obs b))

/-- A measurable function bounded on `[0, t]` is in `L²[0, t]`. (The same as the private
`memLp_two_timeVolume_of_le` of `AnalysisBase.Stochastic.LinearFilteringGaussian`.) -/
private lemma memLp_two_timeVolume_of_le_obs {H : ℝ≥0 → ℝ} (hH : Measurable H) {t : ℝ≥0}
    {M : ℝ} (hHM : ∀ s ≤ t, |H s| ≤ M) : MemLp H 2 (timeVolume 0 t) :=
  MemLp.of_bound hH.aestronglyMeasurable M (by
    filter_upwards [ae_mem_Icc_timeVolume_obs 0 t] with s hs
    rw [Real.norm_eq_abs]
    exact hHM s hs.2)

/-- A function of `L²[0, T]` times a measurable function bounded on `[0, T]` is in `L²[0, T]`. -/
private lemma memLp_mul_of_le_obs {f H : ℝ≥0 → ℝ} {T : ℝ≥0} (hf : MemLp f 2 (timeVolume 0 T))
    (hH : Measurable H) {M : ℝ} (hHM : ∀ s ≤ T, |H s| ≤ M) :
    MemLp (fun t ↦ f t * H t) 2 (timeVolume 0 T) :=
  hf.of_le_mul (hf.aestronglyMeasurable.mul hH.aestronglyMeasurable) (by
    filter_upwards [ae_mem_Icc_timeVolume_obs 0 T] with s hs
    rw [norm_mul, mul_comm M, Real.norm_eq_abs (H s)]
    exact mul_le_mul_of_nonneg_left (hHM s hs.2) (norm_nonneg _))

/-! ### Itô integrals of deterministic integrands -/

/-- A deterministic square integrable integrand `(t, ω) ↦ g t` is in `V(0, T)`: it is jointly
measurable, adapted, and square integrable on `[0, T] × Ω` for a probability measure `P`.
(The same as the private `memV_of_deterministic_span` of
`AnalysisBase.Stochastic.ItoIntegralDeterministicSpan`.) -/
private lemma memV_of_deterministic_obs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hgm : Measurable g) (hg : MemLp g 2 (timeVolume 0 T)) :
    Measurable (Function.uncurry fun t (_ : Ω) ↦ g t) ∧ Adapted ℱ (fun t (_ : Ω) ↦ g t) ∧
      MemLp (Function.uncurry fun t (_ : Ω) ↦ g t) 2 ((timeVolume 0 T).prod P) :=
  ⟨hgm.comp measurable_fst, fun _ ↦ measurable_const,
    hg.comp_measurePreserving measurePreserving_fst⟩

/-- The Itô integral of the zero process is `0`. (The same as the private `itoIntegral_zero_fun`
of `AnalysisBase.Stochastic.ItoIntegralChangeOfIntegrator`.) -/
private lemma itoIntegral_zero_fun_obs {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} : itoIntegral B ℱ P S T (fun _ _ ↦ 0) = 0 := by
  have h := itoIntegral_const_mul_add hB (S := S) (T := T) (f := fun _ _ ↦ (0 : ℝ))
    (g := fun _ _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ measurable_const) MemLp.zero'
    measurable_const (fun _ ↦ measurable_const) MemLp.zero' 1
  simp only [mul_zero, add_zero, one_smul] at h
  simpa using h

/-- **Additivity over intervals** (Øksendal, Theorem 3.2.1 (i)) for `S ≤ U ≤ T`, including the
degenerate cases `S = U` and `U = T`. (The same as the private
`itoIntegral_add_itoIntegral_of_le` of `AnalysisBase.Stochastic.ItoIntegralChangeOfIntegrator`.) -/
private lemma itoIntegral_add_itoIntegral_of_le_obs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (hB : IsFilteredPreBrownianReal B ℱ P) {S U T : ℝ≥0} (hSU : S ≤ U) (hUT : U ≤ T)
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B ℱ P S T f = itoIntegral B ℱ P S U f + itoIntegral B ℱ P U T f := by
  rcases hSU.lt_or_eq with hSU | rfl
  · rcases hUT.lt_or_eq with hUT | rfl
    · exact itoIntegral_add_itoIntegral hB hSU hUT hfm hfa hf
    · rw [itoIntegral_self, add_zero]
  · rw [itoIntegral_self, zero_add]

/-! ### Linearity -/

/-- **Linearity of the noise part**: in the linear filtering problem, for measurable deterministic
`f, g ∈ L²[0, T]` and a constant `c`, `∫_0^T (c f + g) D dV = c ∫_0^T f D dV + ∫_0^T g D dV` in
`L²(P)`. -/
private lemma IsLinearFilteringProblem.itoIntegral_const_mul_add_obs {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) (c : ℝ) :
    itoIntegral V ℱ P 0 T (fun t _ ↦ (c * f t + g t) * D t) =
      c • itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) +
        itoIntegral V ℱ P 0 T (fun t _ ↦ g t * D t) := by
  obtain ⟨M, hM⟩ := h.bounded T
  have hDM : ∀ s ≤ T, |D s| ≤ M := fun s hs ↦ (hM s hs).2.2.2
  have hfV := memV_of_deterministic_obs (ℱ := ℱ) (P := P) (g := fun t ↦ f t * D t)
    (hfm.mul h.measurable_D) (memLp_mul_of_le_obs hf h.measurable_D hDM)
  have hgV := memV_of_deterministic_obs (ℱ := ℱ) (P := P) (g := fun t ↦ g t * D t)
    (hgm.mul h.measurable_D) (memLp_mul_of_le_obs hg h.measurable_D hDM)
  rw [← itoIntegral_const_mul_add (S := 0) h.isFilteredPreBrownianReal_V hfV.1 hfV.2.1 hfV.2.2
    hgV.1 hgV.2.1 hgV.2.2 c]
  congr 1
  funext t ω
  ring

/-- In the linear filtering problem, for `f ∈ L²[0, T]`, almost every path `t ↦ f(t) G(t) X_t(ω)`
is integrable on `[0, T]`: `f G ∈ L²[0, T]` and `X ∈ L²([0, T] × Ω)`. -/
private lemma IsLinearFilteringProblem.ae_integrable_mul_state_obs {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (timeVolume 0 T)) :
    ∀ᵐ ω ∂P, Integrable (fun t ↦ f t * G t * X t ω) (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := h.bounded T
  have hfG : MemLp (fun t ↦ f t * G t) 2 (timeVolume 0 T) :=
    memLp_mul_of_le_obs hf h.measurable_G fun s hs ↦ (hM s hs).2.2.1
  have hprod : Integrable ((fun p : ℝ≥0 × Ω ↦ f p.1 * G p.1) * Function.uncurry X)
      ((timeVolume 0 T).prod P) :=
    (hfG.comp_measurePreserving measurePreserving_fst).integrable_mul (h.memLp_uncurry_state T)
  filter_upwards [hprod.prod_left_ae] with ω hω
  exact hω

/-- **Additivity of `∫_0^T f dZ`**: in the linear filtering problem, for measurable deterministic
`f, g ∈ L²[0, T]`, `∫_0^T (f + g) dZ = ∫_0^T f dZ + ∫_0^T g dZ` almost surely. -/
theorem IsLinearFilteringProblem.observationIntegral_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0}
    {f g : ℝ≥0 → ℝ} (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) (hgm : Measurable g)
    (hg : MemLp g 2 (timeVolume 0 T)) :
    observationIntegral X V G D ℱ P T (fun t ↦ f t + g t) =ᵐ[P]
      fun ω ↦ observationIntegral X V G D ℱ P T f ω + observationIntegral X V G D ℱ P T g ω := by
  have hI := h.itoIntegral_const_mul_add_obs hfm hf hgm hg 1
  rw [one_smul] at hI
  have hI' : itoIntegral V ℱ P 0 T (fun t _ ↦ (f t + g t) * D t) =
      itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) +
        itoIntegral V ℱ P 0 T (fun t _ ↦ g t * D t) := by
    rw [← hI]
    congr 1
    funext t ω
    ring
  filter_upwards [h.ae_integrable_mul_state_obs hf, h.ae_integrable_mul_state_obs hg,
    Lp.coeFn_add (itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t))
      (itoIntegral V ℱ P 0 T (fun t _ ↦ g t * D t))] with ω hfi hgi hω
  simp only [observationIntegral]
  rw [hI', hω, Pi.add_apply]
  have hdrift : ∫ t, (f t + g t) * G t * X t ω ∂(timeVolume 0 T) =
      ∫ t, f t * G t * X t ω ∂(timeVolume 0 T) + ∫ t, g t * G t * X t ω ∂(timeVolume 0 T) := by
    rw [← integral_add hfi hgi]
    congr 1
    funext t
    ring
  rw [hdrift]
  ring

/-- **Homogeneity of `∫_0^T f dZ`**: in the linear filtering problem, for a measurable deterministic
`f ∈ L²[0, T]` and a constant `c`, `∫_0^T c f dZ = c ∫_0^T f dZ` almost surely. -/
theorem IsLinearFilteringProblem.observationIntegral_const_mul {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (timeVolume 0 T)) (c : ℝ) :
    observationIntegral X V G D ℱ P T (fun t ↦ c * f t) =ᵐ[P]
      fun ω ↦ c * observationIntegral X V G D ℱ P T f ω := by
  have hI := h.itoIntegral_const_mul_add_obs hfm hf measurable_const
    (memLp_const (0 : ℝ)) c
  rw [itoIntegral_congr_ae (f := fun t _ ↦ (0 : ℝ) * D t) (g := fun _ _ ↦ 0)
    (ae_of_all _ fun _ ↦ zero_mul _), itoIntegral_zero_fun_obs h.isFilteredPreBrownianReal_V,
    add_zero] at hI
  have hI' : itoIntegral V ℱ P 0 T (fun t _ ↦ c * f t * D t) =
      c • itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t) := by
    rw [← hI]
    congr 1
    funext t ω
    ring
  filter_upwards [Lp.coeFn_smul c (itoIntegral V ℱ P 0 T (fun t _ ↦ f t * D t))] with ω hω
  simp only [observationIntegral]
  rw [hI', hω, Pi.smul_apply, smul_eq_mul]
  have hdrift : ∫ t, c * f t * G t * X t ω ∂(timeVolume 0 T) =
      c * ∫ t, f t * G t * X t ω ∂(timeVolume 0 T) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  rw [hdrift]
  ring

/-! ### Steps -/

/-- **`∫_0^T dZ` over `[0, b)` is `Z_b`**: in the linear filtering problem, for `b ≤ T`, the
integral against the observations of the indicator of `[0, b)` is the observation `Z_b`, almost
surely (as `Z_0 = 0`). -/
theorem IsLinearFilteringProblem.observationIntegral_indicator_Iio_ae_eq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z U V : ℝ≥0 → Ω → ℝ}
    {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) {T b : ℝ≥0} (hb : b ≤ T) :
    observationIntegral X V G D ℱ P T ((Iio b).indicator 1) =ᵐ[P] Z b := by
  have hV := h.isFilteredPreBrownianReal_V
  have hb0 : (0 : ℝ≥0) ≤ b := zero_le
  obtain ⟨M, hM⟩ := h.bounded T
  have hDM : ∀ s ≤ T, |D s| ≤ M := fun s hs ↦ (hM s hs).2.2.2
  -- `D ∈ V(0, b)`
  have hDV := memV_of_deterministic_obs (ℱ := ℱ) (P := P) (g := D) h.measurable_D
    (memLp_two_timeVolume_of_le_obs h.measurable_D (t := b) fun s hs ↦ hDM s (hs.trans hb))
  -- the drift: the indicator restricts `[0, T]` to `[0, b)`
  have hdrift : ∀ ω, ∫ t, (Iio b).indicator 1 t * G t * X t ω ∂(timeVolume 0 T) =
      ∫ t, G t * X t ω ∂(timeVolume 0 b) := by
    intro ω
    have hfun : (fun t ↦ (Iio b).indicator 1 t * G t * X t ω) =
        (Iio b).indicator (fun t ↦ G t * X t ω) := by
      funext t
      by_cases ht : t ∈ Iio b
      · rw [indicator_of_mem ht, indicator_of_mem ht, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, zero_mul]
    rw [hfun, integral_indicator measurableSet_Iio, timeVolume_restrict_Iio_obs hb]
  -- the noise: `1_{[0, b)} D ∈ V(0, T)`, equal to `D` on `[0, b]` and to `0` on `[b, T]`
  have hkm : Measurable fun t ↦ (Iio b).indicator 1 t * D t :=
    (measurable_one.indicator measurableSet_Iio).mul h.measurable_D
  have hkV := memV_of_deterministic_obs (ℱ := ℱ) (P := P)
    (g := fun t ↦ (Iio b).indicator 1 t * D t) hkm
    (memLp_mul_of_le_obs ((memLp_const (1 : ℝ)).indicator measurableSet_Iio.nullMeasurableSet)
      h.measurable_D hDM)
  have h0b : itoIntegral V ℱ P 0 b (fun t _ ↦ (Iio b).indicator 1 t * D t) =
      itoIntegral V ℱ P 0 b (fun t _ ↦ D t) := by
    have hae : (fun t ↦ (Iio b).indicator 1 t * D t) =ᵐ[timeVolume 0 b] fun t ↦ D t := by
      filter_upwards [ae_mem_Ico_timeVolume_obs 0 b] with t ht
      rw [indicator_of_mem (mem_Iio.2 ht.2), Pi.one_apply, one_mul]
    exact itoIntegral_congr_ae (f := fun t _ ↦ (Iio b).indicator 1 t * D t)
      (g := fun t _ ↦ D t)
      ((Measure.quasiMeasurePreserving_fst (μ := timeVolume 0 b) (ν := P)).ae_eq_comp hae)
  have hbT : itoIntegral V ℱ P b T (fun t _ ↦ (Iio b).indicator 1 t * D t) = 0 := by
    have hae : (fun t ↦ (Iio b).indicator 1 t * D t) =ᵐ[timeVolume b T] fun _ ↦ 0 := by
      filter_upwards [ae_mem_Icc_timeVolume_obs b T] with t ht
      rw [indicator_of_notMem (not_lt.2 ht.1), zero_mul]
    rw [itoIntegral_congr_ae (f := fun t _ ↦ (Iio b).indicator 1 t * D t)
      (g := fun _ _ ↦ 0)
      ((Measure.quasiMeasurePreserving_fst (μ := timeVolume b T) (ν := P)).ae_eq_comp hae),
      itoIntegral_zero_fun_obs hV]
  have hI : itoIntegral V ℱ P 0 T (fun t _ ↦ (Iio b).indicator 1 t * D t) =
      itoIntegral V ℱ P 0 b (fun t _ ↦ D t) := by
    rw [itoIntegral_add_itoIntegral_of_le_obs hV hb0 hb hkV.1 hkV.2.1 hkV.2.2, h0b, hbT,
      add_zero]
  filter_upwards [h.observation.ae_eq b,
    itoIntegralW_ae_eq_itoIntegral hV hb0 hDV.1 hDV.2.1 hDV.2.2] with ω hZ hW
  simp only [observationIntegral]
  rw [hZ, hW, h.observation_zero ω, hdrift ω, hI, zero_add]

end AnalysisBase.Stochastic
