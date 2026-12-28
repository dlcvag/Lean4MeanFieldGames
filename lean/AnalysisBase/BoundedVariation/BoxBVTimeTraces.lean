/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVTimeMarginal
import AnalysisBase.BoundedVariation.BoxBVUnique

/-!
# Strong `L¹` time traces for anisotropic bounded variation on the box cylinder

For `u` with `HasBoxBV a b T u g τ u0 uEnd uLat`, the initial and terminal traces are limits in
`L¹(Ω)` of the time sections `u(t,·)`, with the rate of the time measure:

* `HasBoxBV.l1_initial_ae`: for almost every `t ∈ (0,T)`, `u(t,·) ∈ L¹(Ω)` and
  `‖u(t,·) - u0‖_{L¹(Ω)} ≤ |τ|((-∞,t] × Ω)`;
* `HasBoxBV.l1_terminal_ae`: `‖u(t,·) - uEnd‖_{L¹(Ω)} ≤ |τ|([t,∞) × Ω)`;
* `HasBoxBV.tendsto_L1_initial`, `HasBoxBV.tendsto_L1_terminal`: the averaged convergence
  `r⁻¹ ∫₀ʳ ‖u(t,·) - u0‖_{L¹(Ω)} dt → 0`, and the same at `T` with `uEnd`.

The proof: the moment identities of `BoxBVTimeMarginal` hold at almost every `t` for each member of
a countable family of smooth tests uniformly dense in `C_c^∞(Ω)`. By uniform density they hold
for every smooth test, so the signed measures `(u(t,·) - u0) dx` and the pushforward to `Ω` of `τ`
restricted to `(-∞,t] × Ω` are equal (Riesz uniqueness, `boxBV_signed_eq_of_smooth_tests`), and the
variation of the first is at most that of the second.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Family

variable {N : ℕ}

/-- The smooth tests with compact support in the open box. -/
def BoxBVTest (a b : Fin N → ℝ) (ψ : (Fin N → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ boxOpen a b

/-- A countable family of smooth tests with compact support in the open box, uniformly dense
among all such tests. -/
theorem boxBV_exists_countable_tests (a b : Fin N → ℝ) :
    ∃ D : Set ((Fin N → ℝ) → ℝ), D.Countable ∧ (∀ ψ ∈ D, BoxBVTest a b ψ) ∧
      ∀ ψ, BoxBVTest a b ψ → ∀ ε : ℝ, 0 < ε → ∃ ψ' ∈ D, ∀ x, |ψ x - ψ' x| < ε := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : {ψ : (Fin N → ℝ) → ℝ // BoxBVTest a b ψ} → C(Icc a b, ℝ) := fun ψ =>
    ⟨fun x => ψ.1 x.1, ψ.2.1.continuous.comp continuous_subtype_val⟩
  let R : Set C(Icc a b, ℝ) := range e
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense R
  choose g hg using fun p : R => p.2
  refine ⟨(fun p : R => (g p).1) '' t, htc.image _, ?_, fun ψ hψ ε hε => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (g p).2
  · obtain ⟨r, hr, hdist⟩ := htd.exists_dist_lt (⟨e ⟨ψ, hψ⟩, ⟨⟨ψ, hψ⟩, rfl⟩⟩ : R) hε
    refine ⟨(g r).1, ⟨r, hr, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ Icc a b
    · have h1 := ContinuousMap.dist_apply_le_dist (f := e ⟨ψ, hψ⟩) (g := r.1) ⟨x, hx⟩
      have h2 : e (g r) = r.1 := hg r
      have h3 : (g r).1 x = r.1 ⟨x, hx⟩ := by rw [← h2]; rfl
      rw [h3]
      have h5 : |ψ x - r.1 ⟨x, hx⟩| = dist ((e ⟨ψ, hψ⟩) ⟨x, hx⟩) (r.1 ⟨x, hx⟩) := by
        rw [Real.dist_eq]; rfl
      have h4 : dist (e ⟨ψ, hψ⟩) r.1 < ε := hdist
      rw [h5]
      exact h1.trans_lt h4
    · have hx' : x ∉ tsupport ψ := fun h => hx (boxOpen_subset_Icc a b (hψ.2.2 h))
      have hx'' : x ∉ tsupport (g r).1 := fun h => hx (boxOpen_subset_Icc a b ((g r).2.2.2 h))
      rw [image_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport hx'']
      simpa using hε

end Family

section Measures

variable {β : Type*} [MeasurableSpace β] [Nonempty β]

/-- A bound on a spatial moment of a finite signed measure on a set of the cylinder. -/
theorem boxBV_norm_setIntegral_snd_le {τ : SignedMeasure (ℝ × β)} (S : Set (ℝ × β))
    {h : β → ℝ} {ε : ℝ} (hε : ∀ x, |h x| ≤ ε) :
    ‖∫ᵛ z in S, h z.2 ∂•τ‖ ≤ ε * (τ.variation univ).toReal := by
  have hb : ∀ᵐ z ∂(τ.restrict S).variation, ‖h z.2‖ ≤ ε :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hε z.2
  have h1 : ‖∫ᵛ z, h z.2 ∂[ContinuousLinearMap.lsmul ℝ ℝ; τ.restrict S]‖ ≤
      ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        (τ.restrict S).variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const hb
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε (Classical.arbitrary _))
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : (τ.restrict S).variation.real univ ≤ (τ.variation univ).toReal := by
    by_cases hS : MeasurableSet S
    · rw [VectorMeasure.variation_restrict hS, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_mono (subset_univ _)
    · rw [VectorMeasure.restrict_not_measurable _ hS]
      simp
  have h4 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left h2 hε0
  have h5 : 0 ≤ (τ.restrict S).variation.real univ := measureReal_nonneg
  have h6 : ε * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
      (τ.restrict S).variation.real univ ≤ ε * 1 * (τ.variation univ).toReal :=
    mul_le_mul h4 h3 h5 (by positivity)
  rw [mul_one] at h6
  exact h1.trans h6

end Measures

section Traces

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-- A bounded measurable function of `x` is integrable against `τ` restricted to a measurable
set, through the second coordinate. -/
theorem boxBV_integrable_restrict_snd (τ : SignedMeasure (ℝ × (Fin N → ℝ)))
    {S : Set (ℝ × (Fin N → ℝ))} {ψ : (Fin N → ℝ) → ℝ} (hψ : Continuous ψ) {C : ℝ}
    (hC : ∀ x, |ψ x| ≤ C) :
    (τ.restrict S).Integrable (fun z => ψ z.2) := by
  change Integrable _ (τ.restrict S).variation
  exact Integrable.of_bound (hψ.measurable.comp measurable_snd).aestronglyMeasurable C
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z.2)

/-- **From a countable dense family to all smooth tests.** If `f ∈ L¹(Ω)` satisfies
`∫ f χ = ∫_S χ dτ` for the members of a uniformly dense countable family of tests, then it does
for all smooth tests with compact support in `Ω`. -/
theorem boxBV_test_extension {D : Set ((Fin N → ℝ) → ℝ)}
    (hD : ∀ ψ, BoxBVTest a b ψ → ∀ ε : ℝ, 0 < ε → ∃ ψ' ∈ D, ∀ x, |ψ x - ψ' x| < ε)
    (hDt : ∀ ψ ∈ D, BoxBVTest a b ψ) {f : (Fin N → ℝ) → ℝ} (hf : Integrable f (boxMeasure a b))
    (S : Set (ℝ × (Fin N → ℝ)))
    (hDeq : ∀ ψ ∈ D, ∫ x, f x * ψ x ∂boxMeasure a b = ∫ᵛ z in S, ψ z.2 ∂•τ)
    {ψ : (Fin N → ℝ) → ℝ} (hψ : BoxBVTest a b ψ) :
    ∫ x, f x * ψ x ∂boxMeasure a b = ∫ᵛ z in S, ψ z.2 ∂•τ := by
  have hbd : ∀ φ : (Fin N → ℝ) → ℝ, BoxBVTest a b φ → ∃ C, ∀ x, |φ x| ≤ C := fun φ hφ => by
    obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  let E : ((Fin N → ℝ) → ℝ) → ℝ := fun φ =>
    (∫ x, f x * φ x ∂boxMeasure a b) - ∫ᵛ z in S, φ z.2 ∂•τ
  have hAi : ∀ φ, BoxBVTest a b φ → Integrable (fun x => f x * φ x) (boxMeasure a b) :=
    fun φ hφ => boxBV_integrable_box_mul_continuous a b hf hφ.1.continuous
  have hBi : ∀ φ, BoxBVTest a b φ → (τ.restrict S).Integrable (fun z => φ z.2) := fun φ hφ => by
    obtain ⟨C, hC⟩ := hbd φ hφ
    exact boxBV_integrable_restrict_snd τ hφ.1.continuous hC
  have hlip : ∀ φ φ' : (Fin N → ℝ) → ℝ, BoxBVTest a b φ → BoxBVTest a b φ' → ∀ ε : ℝ,
      (∀ x, |φ x - φ' x| ≤ ε) →
      |E φ - E φ'| ≤ ((∫ x, |f x| ∂boxMeasure a b) + (τ.variation univ).toReal) * ε := by
    intro φ φ' hφ hφ' ε hx
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hx (Classical.arbitrary _))
    have h1 : |(∫ x, f x * φ x ∂boxMeasure a b) - ∫ x, f x * φ' x ∂boxMeasure a b| ≤
        (∫ x, |f x| ∂boxMeasure a b) * ε := by
      rw [← integral_sub (hAi φ hφ) (hAi φ' hφ'), ← Real.norm_eq_abs]
      calc ‖∫ x, (f x * φ x - f x * φ' x) ∂boxMeasure a b‖
          ≤ ∫ x, |f x| * ε ∂boxMeasure a b := by
            refine norm_integral_le_of_norm_le (hf.norm.mul_const ε) (Eventually.of_forall ?_)
            intro x
            rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hx x) (abs_nonneg _)
        _ = (∫ x, |f x| ∂boxMeasure a b) * ε := by rw [integral_mul_const]
    have h2 : |(∫ᵛ z in S, φ z.2 ∂•τ) - ∫ᵛ z in S, φ' z.2 ∂•τ| ≤
        ε * (τ.variation univ).toReal := by
      have hsub : (∫ᵛ z in S, φ z.2 ∂•τ) - ∫ᵛ z in S, φ' z.2 ∂•τ =
          ∫ᵛ z in S, (φ z.2 - φ' z.2) ∂•τ :=
        (VectorMeasure.integral_fun_sub (hBi φ hφ) (hBi φ' hφ')).symm
      rw [hsub, ← Real.norm_eq_abs]
      exact boxBV_norm_setIntegral_snd_le S (h := fun x => φ x - φ' x) hx
    have hsum : E φ - E φ' = ((∫ x, f x * φ x ∂boxMeasure a b) -
        ∫ x, f x * φ' x ∂boxMeasure a b) - ((∫ᵛ z in S, φ z.2 ∂•τ) -
        ∫ᵛ z in S, φ' z.2 ∂•τ) := by simp only [E]; ring
    rw [hsum]
    refine (abs_sub _ _).trans ?_
    nlinarith [h1, h2]
  set K : ℝ := (∫ x, |f x| ∂boxMeasure a b) + (τ.variation univ).toReal with hK
  have hK0 : 0 ≤ K := add_nonneg (integral_nonneg fun x => abs_nonneg _) ENNReal.toReal_nonneg
  have hEψ : ∀ ε : ℝ, 0 < ε → |E ψ| ≤ K * ε := fun ε hε => by
    obtain ⟨ψ', hψ', hx⟩ := hD ψ hψ ε hε
    have h0 : E ψ' = 0 := sub_eq_zero.2 (hDeq ψ' hψ')
    have := hlip ψ ψ' hψ (hDt ψ' hψ') ε (fun x => (hx x).le)
    rwa [h0, sub_zero] at this
  have hzero : |E ψ| ≤ 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := |E ψ|))
      (show Tendsto (fun ε : ℝ => K * ε) (𝓝[>] 0) (𝓝 0) by
        have hc : Continuous fun ε : ℝ => K * ε := continuous_const.mul continuous_id
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hEψ ε hε
  have : E ψ = 0 := abs_nonpos_iff.1 hzero
  exact sub_eq_zero.1 this

/-- **`L¹` bound from the moment identity.** If `f ∈ L¹(Ω)` and `∫ f ψ = ∫_S ψ dτ` for every smooth
test `ψ` with compact support in `Ω`, then `‖f‖_{L¹(Ω)} ≤ |τ|(S)`. -/
theorem boxBV_l1_le_of_moments (h : HasBoxBV a b T u g τ u0 uEnd uLat) {f : (Fin N → ℝ) → ℝ}
    (hf : Integrable f (boxMeasure a b)) {S : Set (ℝ × (Fin N → ℝ))} (hS : MeasurableSet S)
    (heq : ∀ ψ, BoxBVTest a b ψ → ∫ x, f x * ψ x ∂boxMeasure a b = ∫ᵛ z in S, ψ z.2 ∂•τ) :
    ∫ x, |f x| ∂boxMeasure a b ≤ (τ.variation S).toReal := by
  set σ : SignedMeasure (Fin N → ℝ) := (boxMeasure a b).withDensityᵥ f with hσ
  set ν : SignedMeasure (Fin N → ℝ) := (τ.restrict S).map Prod.snd with hν
  have hnull : boxMeasure a b (boxOpen a b)ᶜ = 0 := by
    have := ae_iff.1 (ae_restrict_mem (μ := (volume : Measure (Fin N → ℝ)))
      (measurableSet_boxOpen a b))
    exact this
  have hσ0 : σ.variation (boxOpen a b)ᶜ = 0 :=
    boxBV_variation_eq_zero_of_forall σ (measurableSet_boxOpen a b).compl fun A hA hAS => by
      rw [hσ, withDensityᵥ_apply hf hA,
        Measure.restrict_eq_zero.mpr (measure_mono_null hAS hnull)]
      simp
  have hν0 : ν.variation (boxOpen a b)ᶜ = 0 :=
    boxBV_variation_eq_zero_of_forall ν (measurableSet_boxOpen a b).compl fun A hA hAS => by
      rw [hν, VectorMeasure.map_apply _ measurable_snd hA,
        VectorMeasure.restrict_apply _ hS (measurable_snd hA)]
      refine h.carried _ ((measurable_snd hA).inter hS) (Set.disjoint_left.2 fun z hz hzc => ?_)
      exact hAS hz.1 hzc.2
  have hσν : σ = ν := by
    refine boxBV_signed_eq_of_smooth_tests (isOpen_boxOpen a b) hσ0 hν0
      fun ψ hψ hc hs => ?_
    have hT : BoxBVTest a b ψ := ⟨hψ, hc, hs⟩
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
    have hC' : ∀ x, |ψ x| ≤ C := fun x => by simpa [Real.norm_eq_abs] using hC x
    rw [hσ, boxBV_integral_withDensityᵥ_bounded hf hψ.continuous.aestronglyMeasurable (C := C)
      (Eventually.of_forall hC), hν]
    have hm := hψ.continuous.aestronglyMeasurable (μ := (τ.restrict S).variation.map Prod.snd)
    rw [VectorMeasure.integral_map measurable_snd hm
      (boxBV_integrable_restrict_snd τ hψ.continuous hC'), ← heq ψ hT]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have h1 : σ.variation univ = ENNReal.ofReal (∫ x, |f x| ∂boxMeasure a b) := by
    rw [hσ, Measure.variation_withDensityᵥ hf, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_norm_eq_lintegral_enorm hf]
    simp only [Real.norm_eq_abs]
  have h2 : ν.variation univ ≤ τ.variation S := by
    rw [hν]
    refine (Measure.le_iff'.mp VectorMeasure.variation_map_le univ).trans ?_
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      VectorMeasure.variation_restrict hS, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [hσν] at h1
  have h3 : ENNReal.ofReal (∫ x, |f x| ∂boxMeasure a b) ≤ τ.variation S := h1 ▸ h2
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h3

/-- **Strong `L¹` initial trace.** For almost every `t ∈ (0,T)`, the section `u(t,·)` is
integrable and `‖u(t,·) - u0‖_{L¹(Ω)} ≤ |τ|((-∞,t] × Ω)`. -/
theorem HasBoxBV.l1_initial_ae (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x) - u0 x) (boxMeasure a b) ∧
      ∫ x, |u (t, x) - u0 x| ∂boxMeasure a b ≤ (τ.variation (Prod.fst ⁻¹' Iic t)).toReal := by
  obtain ⟨D, hDc, hDt, hDd⟩ := boxBV_exists_countable_tests a b
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    rw [← boxCylinderMeasure_eq_prod]; exact h.integrable_u
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (fun x => u (t, x)) (boxMeasure a b) :=
    hu'.prod_right_ae
  have hD' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ ψ ∈ D,
      boxBVMoment a b u ψ t = (∫ x, u0 x * ψ x ∂boxMeasure a b) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic t, ψ z.2 ∂•τ :=
    (ae_ball_iff hDc).mpr fun ψ hψ => h.moment_initial_ae ((hDt ψ hψ).1.of_le (by simp))
  filter_upwards [hsec, hD'] with t hts htD
  have hfi : Integrable (fun x => u (t, x) - u0 x) (boxMeasure a b) := hts.sub h.integrable_u0
  refine ⟨hfi, boxBV_l1_le_of_moments h hfi (measurable_fst measurableSet_Iic) fun ψ hψ => ?_⟩
  refine boxBV_test_extension hDd hDt hfi _ (fun ψ' hψ' => ?_) hψ
  have e := htD ψ' hψ'
  have i1 := boxBV_integrable_box_mul_continuous a b hts (hDt ψ' hψ').1.continuous
  have i2 := boxBV_integrable_box_mul_continuous a b h.integrable_u0 (hDt ψ' hψ').1.continuous
  have : ∫ x, (u (t, x) - u0 x) * ψ' x ∂boxMeasure a b =
      (∫ x, u (t, x) * ψ' x ∂boxMeasure a b) - ∫ x, u0 x * ψ' x ∂boxMeasure a b := by
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [this]
  simp only [boxBVMoment] at e
  linarith

/-- **Strong `L¹` terminal trace.** For almost every `t ∈ (0,T)`, the section `u(t,·)` is
integrable and `‖u(t,·) - uEnd‖_{L¹(Ω)} ≤ |τ|([t,∞) × Ω)`. -/
theorem HasBoxBV.l1_terminal_ae (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x) - uEnd x) (boxMeasure a b) ∧
      ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b ≤ (τ.variation (Prod.fst ⁻¹' Ici t)).toReal := by
  obtain ⟨D, hDc, hDt, hDd⟩ := boxBV_exists_countable_tests a b
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    rw [← boxCylinderMeasure_eq_prod]; exact h.integrable_u
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (fun x => u (t, x)) (boxMeasure a b) :=
    hu'.prod_right_ae
  have hD' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ ψ ∈ D,
      boxBVMoment a b u ψ t = (∫ x, uEnd x * ψ x ∂boxMeasure a b) -
        ∫ᵛ z in Prod.fst ⁻¹' Ici t, ψ z.2 ∂•τ :=
    (ae_ball_iff hDc).mpr fun ψ hψ => h.moment_terminal_ae ((hDt ψ hψ).1.of_le (by simp))
  filter_upwards [hsec, hD'] with t hts htD
  have hfi : Integrable (fun x => uEnd x - u (t, x)) (boxMeasure a b) :=
    h.integrable_uEnd.sub hts
  have hmain := boxBV_l1_le_of_moments h hfi (measurable_fst measurableSet_Ici) fun ψ hψ => by
    refine boxBV_test_extension hDd hDt hfi _ (fun ψ' hψ' => ?_) hψ
    have e := htD ψ' hψ'
    have i1 := boxBV_integrable_box_mul_continuous a b hts (hDt ψ' hψ').1.continuous
    have i2 := boxBV_integrable_box_mul_continuous a b h.integrable_uEnd
      (hDt ψ' hψ').1.continuous
    have : ∫ x, (uEnd x - u (t, x)) * ψ' x ∂boxMeasure a b =
        (∫ x, uEnd x * ψ' x ∂boxMeasure a b) - ∫ x, u (t, x) * ψ' x ∂boxMeasure a b := by
      rw [← integral_sub i2 i1]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    rw [this]
    simp only [boxBVMoment] at e
    linarith
  refine ⟨hts.sub h.integrable_uEnd, ?_⟩
  have habs : ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b = ∫ x, |uEnd x - u (t, x)| ∂boxMeasure a b :=
    integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
  rw [habs]
  exact hmain

/-- The mass of the time measure in `{s ≤ r}` tends to zero as `r → 0+`. -/
theorem boxBV_tendsto_variation_Iic (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => (τ.variation (Prod.fst ⁻¹' Iic r)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Iic r : Set (ℝ × (Fin N → ℝ)))) (a := (0 : ℝ))
    (fun r _ => (measurable_fst measurableSet_Iic).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Iic_subset_Iic.2 hij))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hnull : τ.variation (⋂ r > (0 : ℝ), (Prod.fst ⁻¹' Iic r : Set (ℝ × (Fin N → ℝ)))) = 0 := by
    refine measure_mono_null ?_ h.variation_compl_eq_zero
    intro z hz hzc
    have hz' : ∀ r > (0 : ℝ), z.1 ≤ r := fun r hr => mem_iInter₂.1 hz r hr
    have := hz' (z.1 / 2) (by linarith [hzc.1.1])
    linarith [hzc.1.1]
  rw [hnull] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- The mass of the time measure in `{s ≥ T - r}` tends to zero as `r → 0+`. -/
theorem boxBV_tendsto_variation_Ici (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Ici (T - r) : Set (ℝ × (Fin N → ℝ)))) (a := (0 : ℝ))
    (fun r _ => (measurable_fst measurableSet_Ici).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Ici_subset_Ici.2 (by linarith)))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hnull : τ.variation
      (⋂ r > (0 : ℝ), (Prod.fst ⁻¹' Ici (T - r) : Set (ℝ × (Fin N → ℝ)))) = 0 := by
    refine measure_mono_null ?_ h.variation_compl_eq_zero
    intro z hz hzc
    have hz' : ∀ r > (0 : ℝ), T - r ≤ z.1 := fun r hr => mem_iInter₂.1 hz r hr
    have := hz' ((T - z.1) / 2) (by linarith [hzc.1.2])
    linarith [hzc.1.2]
  rw [hnull] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- **Averaged strong convergence at the initial time.**
`r⁻¹ ∫₀ʳ ‖u(t,·) - u0‖_{L¹(Ω)} dt → 0` as `r → 0+`. -/
theorem HasBoxBV.tendsto_L1_initial (hT : 0 < T) (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |u (t, x) - u0 x| ∂boxMeasure a b)
      (𝓝[>] 0) (𝓝 0) := by
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    rw [← boxCylinderMeasure_eq_prod]; exact h.integrable_u
  have hu0 : Integrable (fun z : ℝ × (Fin N → ℝ) => u0 z.2)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    have := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod
      h.integrable_u0
    simpa using this
  have hG : Integrable (fun t => ∫ x, |u (t, x) - u0 x| ∂boxMeasure a b)
      (volume.restrict (Ioo 0 T)) :=
    (hu'.sub hu0).norm.integral_prod_left
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) ?_ (boxBV_tendsto_variation_Iic h)
  · by_cases hr : 0 ≤ r
    · exact mul_nonneg (inv_nonneg.2 hr) (setIntegral_nonneg measurableSet_Ioc fun t _ =>
        integral_nonneg fun x => abs_nonneg _)
    · have hr' : r < 0 := not_le.1 hr
      simp [Ioc_eq_empty (not_lt.2 hr'.le)]
  · filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hsub : Ioc 0 r ⊆ Ioo 0 T := Ioc_subset_Ioo_right hr.2
    have hGi : IntegrableOn (fun t => ∫ x, |u (t, x) - u0 x| ∂boxMeasure a b) (Ioc 0 r) :=
      hG.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioc 0 r)),
        ∫ x, |u (t, x) - u0 x| ∂boxMeasure a b ≤
          (τ.variation (Prod.fst ⁻¹' Iic r)).toReal := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.l1_initial_ae,
        ae_restrict_mem measurableSet_Ioc] with t ht htm
      refine ht.2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
      exact preimage_mono (Iic_subset_Iic.2 htm.2)
    have hgi : IntegrableOn (fun _ : ℝ => (τ.variation (Prod.fst ⁻¹' Iic r)).toReal) (Ioc 0 r) :=
      integrableOn_const (by simp)
    have h1 := setIntegral_mono_ae_restrict hGi hgi hbound
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.1.le, sub_zero, smul_eq_mul] at h1
    calc r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |u (t, x) - u0 x| ∂boxMeasure a b
        ≤ r⁻¹ * (r * (τ.variation (Prod.fst ⁻¹' Iic r)).toReal) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr.1.le)
      _ = (τ.variation (Prod.fst ⁻¹' Iic r)).toReal := by
          field_simp [hr.1.ne']

/-- **Averaged strong convergence at the terminal time.**
`r⁻¹ ∫_{T-r}^T ‖u(t,·) - uEnd‖_{L¹(Ω)} dt → 0` as `r → 0+`. -/
theorem HasBoxBV.tendsto_L1_terminal (hT : 0 < T) (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ico (T - r) T, ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b)
      (𝓝[>] 0) (𝓝 0) := by
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    rw [← boxCylinderMeasure_eq_prod]; exact h.integrable_u
  have hu0 : Integrable (fun z : ℝ × (Fin N → ℝ) => uEnd z.2)
      ((volume.restrict (Ioo 0 T)).prod (boxMeasure a b)) := by
    have := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod
      h.integrable_uEnd
    simpa using this
  have hG : Integrable (fun t => ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b)
      (volume.restrict (Ioo 0 T)) :=
    (hu'.sub hu0).norm.integral_prod_left
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) ?_ (boxBV_tendsto_variation_Ici h)
  · by_cases hr : 0 ≤ r
    · exact mul_nonneg (inv_nonneg.2 hr) (setIntegral_nonneg measurableSet_Ico fun t _ =>
        integral_nonneg fun x => abs_nonneg _)
    · have hr' : r < 0 := not_le.1 hr
      simp [Ico_eq_empty (not_lt.2 (by linarith : T ≤ T - r))]
  · filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hsub : Ico (T - r) T ⊆ Ioo 0 T := fun t ht => ⟨by linarith [ht.1, hr.2], ht.2⟩
    have hGi : IntegrableOn (fun t => ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b) (Ico (T - r) T) :=
      hG.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbound : ∀ᵐ t ∂(volume.restrict (Ico (T - r) T)),
        ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b ≤
          (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.l1_terminal_ae,
        ae_restrict_mem measurableSet_Ico] with t ht htm
      refine ht.2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
      exact preimage_mono (Ici_subset_Ici.2 htm.1)
    have hgi : IntegrableOn (fun _ : ℝ => (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal)
        (Ico (T - r) T) := integrableOn_const (by simp)
    have h1 := setIntegral_mono_ae_restrict hGi hgi hbound
    rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith [hr.1]), sub_sub_cancel,
      smul_eq_mul] at h1
    calc r⁻¹ * ∫ t in Ico (T - r) T, ∫ x, |u (t, x) - uEnd x| ∂boxMeasure a b
        ≤ r⁻¹ * (r * (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr.1.le)
      _ = (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal := by
          field_simp [hr.1.ne']

end Traces

end

end AnalysisBase.BoundedVariation
