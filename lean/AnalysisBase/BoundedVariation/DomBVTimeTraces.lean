/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVSlices
import AnalysisBase.BoundedVariation.DomBVTimeMarginal
import AnalysisBase.BoundedVariation.BoxBVTimeTraces

/-!
# Strong `L¹` time traces for the BV class on a domain cylinder

For `u` with `HasDomBV Ω μ T u g τ u0 uEnd uLat`, the initial and terminal traces are limits in
`L¹(Ω)` of the time sections `u(t,·)`, at the rate of the time measure:

* `HasDomBV.l1_initial_ae`: for almost every `t ∈ (0,T)`, `u(t,·) ∈ L¹(Ω)` and
  `‖u(t,·) - u0‖_{L¹(Ω)} ≤ |τ|((-∞,t] × Ω)`;
* `HasDomBV.l1_terminal_ae`: `‖u(t,·) - uEnd‖_{L¹(Ω)} ≤ |τ|([t,∞) × Ω)`;
* `HasDomBV.tendsto_L1_initial`, `HasDomBV.tendsto_L1_terminal`: the averaged convergence
  `r⁻¹ ∫₀ʳ ‖u(t,·) - u0‖_{L¹(Ω)} dt → 0`, and the same at `T` with `uEnd`;
* `HasDomBV.initial_L1_le`, `HasDomBV.terminal_L1_le`: the bounds
  `‖u0‖_{L¹(Ω)}, ‖uEnd‖_{L¹(Ω)} ≤ ‖u‖_{L¹(Q)} / T + |τ|(Q)`.

Mirrors `BoxBVTimeTraces` (`HasBoxBV.l1_initial_ae`, `HasBoxBV.l1_terminal_ae`,
`HasBoxBV.tendsto_L1_initial`, `HasBoxBV.tendsto_L1_terminal`). The proof is the same: the moment
identities of `DomBVTimeMarginal` hold at almost every `t` for each member of a countable family of
tests uniformly dense among the `C_c^∞(Ω)` tests; by density they hold for every test, so the
signed measures `(u(t,·) - u0) dx` and the pushforward of `τ|_{s ≤ t}` to `Ω` agree (Riesz
uniqueness, `boxBV_signed_eq_of_smooth_tests`), and the variation of the first is at most that of
the second. The countable family comes from `domBV_exists_countable_C1_dense` (the box version
uses `C(Icc a b, ℝ)` directly).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric AnalysisBase.Domains AnalysisBase.Sobolev.OpenWeak
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Traces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- A countable family of tests of `Ω` (smooth, compactly supported in `Ω`) which is uniformly
dense among all such tests (mirrors `boxBV_exists_countable_tests`). -/
theorem domBV_exists_countable_tests (hbdd : Bornology.IsBounded Ω) :
    ∃ D : Set (E → ℝ), D.Countable ∧ (∀ ψ ∈ D, IsTestOn Ω ψ) ∧
      ∀ ψ, IsTestOn Ω ψ → ∀ ε : ℝ, 0 < ε → ∃ ψ' ∈ D, ∀ x, |ψ x - ψ' x| < ε := by
  obtain ⟨D, hDc, hDP, hDd⟩ := domBV_exists_countable_C1_dense hbdd.isCompact_closure
    (IsTestOn Ω) (fun ψ hψ => hψ.1.of_le (by exact_mod_cast le_top))
  refine ⟨D, hDc, hDP, fun ψ hψ ε hε => ?_⟩
  obtain ⟨ψ', hψ', hx⟩ := hDd ψ hψ ε hε
  refine ⟨ψ', hψ', fun x => ?_⟩
  by_cases hxc : x ∈ closure Ω
  · exact (hx x hxc).1
  · have h1 : x ∉ tsupport ψ := fun h => hxc (subset_closure (hψ.2.2 h))
    have h2 : x ∉ tsupport ψ' := fun h => hxc (subset_closure ((hDP ψ' hψ').2.2 h))
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
    simpa using hε

/-- A bounded measurable function of `x` is integrable against `τ` restricted to a measurable
set, through the second coordinate. -/
theorem domBV_integrable_restrict_snd (τ : SignedMeasure (ℝ × E))
    {S : Set (ℝ × E)} {ψ : E → ℝ} (hψ : Continuous ψ) {C : ℝ}
    (hC : ∀ x, |ψ x| ≤ C) :
    (τ.restrict S).Integrable (fun z => ψ z.2) := by
  change Integrable _ (τ.restrict S).variation
  exact Integrable.of_bound (hψ.measurable.comp measurable_snd).aestronglyMeasurable C
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z.2)

/-- **From a countable dense family to all smooth tests.** If `f ∈ L¹(Ω)` satisfies
`∫ f χ = ∫_S χ dτ` for the members of a uniformly dense countable family of tests, then it does
for all smooth tests with compact support in `Ω`. -/
theorem domBV_test_extension (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {D : Set (E → ℝ)}
    (hD : ∀ ψ, IsTestOn Ω ψ → ∀ ε : ℝ, 0 < ε → ∃ ψ' ∈ D, ∀ x, |ψ x - ψ' x| < ε)
    (hDt : ∀ ψ ∈ D, IsTestOn Ω ψ) {f : E → ℝ} (hf : Integrable f (μ.restrict Ω))
    (S : Set (ℝ × E))
    (hDeq : ∀ ψ ∈ D, ∫ x, f x * ψ x ∂μ.restrict Ω = ∫ᵛ z in S, ψ z.2 ∂•τ)
    {ψ : E → ℝ} (hψ : IsTestOn Ω ψ) :
    ∫ x, f x * ψ x ∂μ.restrict Ω = ∫ᵛ z in S, ψ z.2 ∂•τ := by
  have hbd : ∀ φ : E → ℝ, IsTestOn Ω φ → ∃ C, ∀ x, |φ x| ≤ C := fun φ hφ => by
    obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  let Df : (E → ℝ) → ℝ := fun φ =>
    (∫ x, f x * φ x ∂μ.restrict Ω) - ∫ᵛ z in S, φ z.2 ∂•τ
  have hAi : ∀ φ, IsTestOn Ω φ → Integrable (fun x => f x * φ x) (μ.restrict Ω) :=
    fun φ hφ => domBV_integrable_restrict_mul_continuous hΩ hbdd hf hφ.1.continuous
  have hBi : ∀ φ, IsTestOn Ω φ → (τ.restrict S).Integrable (fun z => φ z.2) := fun φ hφ => by
    obtain ⟨C, hC⟩ := hbd φ hφ
    exact domBV_integrable_restrict_snd τ hφ.1.continuous hC
  have hlip : ∀ φ φ' : E → ℝ, IsTestOn Ω φ → IsTestOn Ω φ' → ∀ ε : ℝ,
      (∀ x, |φ x - φ' x| ≤ ε) →
      |Df φ - Df φ'| ≤ ((∫ x, |f x| ∂μ.restrict Ω) + (τ.variation univ).toReal) * ε := by
    intro φ φ' hφ hφ' ε hx
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hx (Classical.arbitrary _))
    have h1 : |(∫ x, f x * φ x ∂μ.restrict Ω) - ∫ x, f x * φ' x ∂μ.restrict Ω| ≤
        (∫ x, |f x| ∂μ.restrict Ω) * ε := by
      rw [← integral_sub (hAi φ hφ) (hAi φ' hφ'), ← Real.norm_eq_abs]
      calc ‖∫ x, (f x * φ x - f x * φ' x) ∂μ.restrict Ω‖
          ≤ ∫ x, |f x| * ε ∂μ.restrict Ω := by
            refine norm_integral_le_of_norm_le (hf.norm.mul_const ε) (Eventually.of_forall ?_)
            intro x
            rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hx x) (abs_nonneg _)
        _ = (∫ x, |f x| ∂μ.restrict Ω) * ε := by rw [integral_mul_const]
    have h2 : |(∫ᵛ z in S, φ z.2 ∂•τ) - ∫ᵛ z in S, φ' z.2 ∂•τ| ≤
        ε * (τ.variation univ).toReal := by
      have hsub : (∫ᵛ z in S, φ z.2 ∂•τ) - ∫ᵛ z in S, φ' z.2 ∂•τ =
          ∫ᵛ z in S, (φ z.2 - φ' z.2) ∂•τ :=
        (VectorMeasure.integral_fun_sub (hBi φ hφ) (hBi φ' hφ')).symm
      rw [hsub, ← Real.norm_eq_abs]
      exact boxBV_norm_setIntegral_snd_le S (h := fun x => φ x - φ' x) hx
    have hsum : Df φ - Df φ' = ((∫ x, f x * φ x ∂μ.restrict Ω) -
        ∫ x, f x * φ' x ∂μ.restrict Ω) - ((∫ᵛ z in S, φ z.2 ∂•τ) -
        ∫ᵛ z in S, φ' z.2 ∂•τ) := by simp only [Df]; ring
    rw [hsum]
    refine (abs_sub _ _).trans ?_
    nlinarith [h1, h2]
  set K : ℝ := (∫ x, |f x| ∂μ.restrict Ω) + (τ.variation univ).toReal with hK
  have hK0 : 0 ≤ K := add_nonneg (integral_nonneg fun x => abs_nonneg _) ENNReal.toReal_nonneg
  have hEψ : ∀ ε : ℝ, 0 < ε → |Df ψ| ≤ K * ε := fun ε hε => by
    obtain ⟨ψ', hψ', hx⟩ := hD ψ hψ ε hε
    have h0 : Df ψ' = 0 := sub_eq_zero.2 (hDeq ψ' hψ')
    have := hlip ψ ψ' hψ (hDt ψ' hψ') ε (fun x => (hx x).le)
    rwa [h0, sub_zero] at this
  have hzero : |Df ψ| ≤ 0 := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := |Df ψ|))
      (show Tendsto (fun ε : ℝ => K * ε) (𝓝[>] 0) (𝓝 0) by
        have hc : Continuous fun ε : ℝ => K * ε := continuous_const.mul continuous_id
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hEψ ε hε
  have : Df ψ = 0 := abs_nonpos_iff.1 hzero
  exact sub_eq_zero.1 this

/-- **`L¹` bound from the moment identity.** If `f ∈ L¹(Ω)` and `∫ f ψ = ∫_S ψ dτ` for every smooth
test `ψ` with compact support in `Ω`, then `‖f‖_{L¹(Ω)} ≤ |τ|(S)`. -/
theorem domBV_l1_le_of_moments (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) {f : E → ℝ}
    (hf : Integrable f (μ.restrict Ω)) {S : Set (ℝ × E)} (hS : MeasurableSet S)
    (heq : ∀ ψ, IsTestOn Ω ψ → ∫ x, f x * ψ x ∂μ.restrict Ω = ∫ᵛ z in S, ψ z.2 ∂•τ) :
    ∫ x, |f x| ∂μ.restrict Ω ≤ (τ.variation S).toReal := by
  have hΩ := hC.isOpen_domain
  have := domBV_isFiniteMeasure_restrict (μ := μ) hbdd
  set σ : SignedMeasure E := (μ.restrict Ω).withDensityᵥ f with hσ
  set ν : SignedMeasure E := (τ.restrict S).map Prod.snd with hν
  have hnull : μ.restrict Ω Ωᶜ = 0 := by
    rw [Measure.restrict_apply hΩ.measurableSet.compl]; simp
  have hσ0 : σ.variation Ωᶜ = 0 :=
    boxBV_variation_eq_zero_of_forall σ hΩ.measurableSet.compl fun A hA hAS => by
      rw [hσ, withDensityᵥ_apply hf hA,
        Measure.restrict_eq_zero.mpr (measure_mono_null hAS hnull)]
      simp
  have hν0 : ν.variation Ωᶜ = 0 :=
    boxBV_variation_eq_zero_of_forall ν hΩ.measurableSet.compl fun A hA hAS => by
      rw [hν, VectorMeasure.map_apply _ measurable_snd hA,
        VectorMeasure.restrict_apply _ hS (measurable_snd hA)]
      refine h.carried _ ((measurable_snd hA).inter hS) (Set.disjoint_left.2 fun z hz hzc => ?_)
      exact hAS hz.1 hzc.2
  have hσν : σ = ν := by
    refine boxBV_signed_eq_of_smooth_tests hΩ hσ0 hν0
      fun ψ hψ hc hs => ?_
    have hT : IsTestOn Ω ψ := ⟨hψ, hc, hs⟩
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
    have hC' : ∀ x, |ψ x| ≤ C := fun x => by simpa [Real.norm_eq_abs] using hC x
    rw [hσ, boxBV_integral_withDensityᵥ_bounded hf hψ.continuous.aestronglyMeasurable (C := C)
      (Eventually.of_forall hC), hν]
    have hm := hψ.continuous.aestronglyMeasurable (μ := (τ.restrict S).variation.map Prod.snd)
    rw [VectorMeasure.integral_map measurable_snd hm
      (domBV_integrable_restrict_snd τ hψ.continuous hC'), ← heq ψ hT]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have h1 : σ.variation univ = ENNReal.ofReal (∫ x, |f x| ∂μ.restrict Ω) := by
    rw [hσ, Measure.variation_withDensityᵥ hf, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_norm_eq_lintegral_enorm hf]
    simp only [Real.norm_eq_abs]
  have h2 : ν.variation univ ≤ τ.variation S := by
    rw [hν]
    refine (Measure.le_iff'.mp VectorMeasure.variation_map_le univ).trans ?_
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      VectorMeasure.variation_restrict hS, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [hσν] at h1
  have h3 : ENNReal.ofReal (∫ x, |f x| ∂μ.restrict Ω) ≤ τ.variation S := h1 ▸ h2
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h3

namespace HasDomBV

/-- **Strong `L¹` initial trace.** For almost every `t ∈ (0,T)`, the section `u(t,·)` is
integrable and `‖u(t,·) - u0‖_{L¹(Ω)} ≤ |τ|((-∞,t] × Ω)`. -/
theorem l1_initial_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x) - u0 x) (μ.restrict Ω) ∧
      ∫ x, |u (t, x) - u0 x| ∂μ.restrict Ω ≤ (τ.variation (Prod.fst ⁻¹' Iic t)).toReal := by
  have hΩ := hC.isOpen_domain
  obtain ⟨D, hDc, hDt, hDd⟩ := domBV_exists_countable_tests (Ω := Ω) hbdd
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (μ.restrict Ω)) := by
    rw [← domCylinderMeasure_eq_prod]; exact h.integrable_u
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (fun x => u (t, x)) (μ.restrict Ω) :=
    hu'.prod_right_ae
  have hD' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ ψ ∈ D,
      domBVMoment μ Ω u ψ t = (∫ x, u0 x * ψ x ∂μ.restrict Ω) +
        ∫ᵛ z in Prod.fst ⁻¹' Iic t, ψ z.2 ∂•τ :=
    (ae_ball_iff hDc).mpr fun ψ hψ => h.moment_initial_ae hC hbdd ((hDt ψ hψ).1.of_le (by simp))
  filter_upwards [hsec, hD'] with t hts htD
  have hfi : Integrable (fun x => u (t, x) - u0 x) (μ.restrict Ω) := hts.sub h.integrable_u0
  refine ⟨hfi, domBV_l1_le_of_moments hC hbdd h hfi (measurable_fst measurableSet_Iic)
    fun ψ hψ => ?_⟩
  refine domBV_test_extension hΩ hbdd hDd hDt hfi _ (fun ψ' hψ' => ?_) hψ
  have e := htD ψ' hψ'
  have i1 := domBV_integrable_restrict_mul_continuous hΩ hbdd hts (hDt ψ' hψ').1.continuous
  have i2 := domBV_integrable_restrict_mul_continuous hΩ hbdd h.integrable_u0
    (hDt ψ' hψ').1.continuous
  have : ∫ x, (u (t, x) - u0 x) * ψ' x ∂μ.restrict Ω =
      (∫ x, u (t, x) * ψ' x ∂μ.restrict Ω) - ∫ x, u0 x * ψ' x ∂μ.restrict Ω := by
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [this]
  simp only [domBVMoment] at e
  linarith

/-- **Strong `L¹` terminal trace.** For almost every `t ∈ (0,T)`, the section `u(t,·)` is
integrable and `‖u(t,·) - uEnd‖_{L¹(Ω)} ≤ |τ|([t,∞) × Ω)`. -/
theorem l1_terminal_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => u (t, x) - uEnd x) (μ.restrict Ω) ∧
      ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω ≤ (τ.variation (Prod.fst ⁻¹' Ici t)).toReal := by
  have hΩ := hC.isOpen_domain
  obtain ⟨D, hDc, hDt, hDd⟩ := domBV_exists_countable_tests (Ω := Ω) hbdd
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (μ.restrict Ω)) := by
    rw [← domCylinderMeasure_eq_prod]; exact h.integrable_u
  have hsec : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), Integrable (fun x => u (t, x)) (μ.restrict Ω) :=
    hu'.prod_right_ae
  have hD' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ ψ ∈ D,
      domBVMoment μ Ω u ψ t = (∫ x, uEnd x * ψ x ∂μ.restrict Ω) -
        ∫ᵛ z in Prod.fst ⁻¹' Ici t, ψ z.2 ∂•τ :=
    (ae_ball_iff hDc).mpr fun ψ hψ => h.moment_terminal_ae hC hbdd ((hDt ψ hψ).1.of_le (by simp))
  filter_upwards [hsec, hD'] with t hts htD
  have hfi : Integrable (fun x => uEnd x - u (t, x)) (μ.restrict Ω) :=
    h.integrable_uEnd.sub hts
  have hmain := domBV_l1_le_of_moments hC hbdd h hfi (measurable_fst measurableSet_Ici)
    fun ψ hψ => by
    refine domBV_test_extension hΩ hbdd hDd hDt hfi _ (fun ψ' hψ' => ?_) hψ
    have e := htD ψ' hψ'
    have i1 := domBV_integrable_restrict_mul_continuous hΩ hbdd hts (hDt ψ' hψ').1.continuous
    have i2 := domBV_integrable_restrict_mul_continuous hΩ hbdd h.integrable_uEnd
      (hDt ψ' hψ').1.continuous
    have : ∫ x, (uEnd x - u (t, x)) * ψ' x ∂μ.restrict Ω =
        (∫ x, uEnd x * ψ' x ∂μ.restrict Ω) - ∫ x, u (t, x) * ψ' x ∂μ.restrict Ω := by
      rw [← integral_sub i2 i1]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    rw [this]
    simp only [domBVMoment] at e
    linarith
  refine ⟨hts.sub h.integrable_uEnd, ?_⟩
  have habs : ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω = ∫ x, |uEnd x - u (t, x)| ∂μ.restrict Ω :=
    integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)
  rw [habs]
  exact hmain

end HasDomBV

/-- The mass of the time measure in `{s ≤ r}` tends to zero as `r → 0+`. -/
theorem domBV_tendsto_variation_Iic (hC : C2Collar Ω δ U)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => (τ.variation (Prod.fst ⁻¹' Iic r)).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Iic r : Set (ℝ × E))) (a := (0 : ℝ))
    (fun r _ => (measurable_fst measurableSet_Iic).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Iic_subset_Iic.2 hij))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hnull : τ.variation (⋂ r > (0 : ℝ), (Prod.fst ⁻¹' Iic r : Set (ℝ × E))) = 0 := by
    refine measure_mono_null ?_ (h.variation_compl_eq_zero hC)
    intro z hz hzc
    have hz' : ∀ r > (0 : ℝ), z.1 ≤ r := fun r hr => mem_iInter₂.1 hz r hr
    have := hz' (z.1 / 2) (by linarith [hzc.1.1])
    linarith [hzc.1.1]
  rw [hnull] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- The mass of the time measure in `{s ≥ T - r}` tends to zero as `r → 0+`. -/
theorem domBV_tendsto_variation_Ici (hC : C2Collar Ω δ U)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_measure_biInter_gt (μ := τ.variation)
    (s := fun r : ℝ => (Prod.fst ⁻¹' Ici (T - r) : Set (ℝ × E))) (a := (0 : ℝ))
    (fun r _ => (measurable_fst measurableSet_Ici).nullMeasurableSet)
    (fun i j _ hij => preimage_mono (Ici_subset_Ici.2 (by linarith)))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hnull : τ.variation
      (⋂ r > (0 : ℝ), (Prod.fst ⁻¹' Ici (T - r) : Set (ℝ × E))) = 0 := by
    refine measure_mono_null ?_ (h.variation_compl_eq_zero hC)
    intro z hz hzc
    have hz' : ∀ r > (0 : ℝ), T - r ≤ z.1 := fun r hr => mem_iInter₂.1 hz r hr
    have := hz' ((T - z.1) / 2) (by linarith [hzc.1.2])
    linarith [hzc.1.2]
  rw [hnull] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

namespace HasDomBV

/-- **Averaged strong convergence at the initial time.**
`r⁻¹ ∫₀ʳ ‖u(t,·) - u0‖_{L¹(Ω)} dt → 0` as `r → 0+`. -/
theorem tendsto_L1_initial (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hT : 0 < T) (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |u (t, x) - u0 x| ∂μ.restrict Ω)
      (𝓝[>] 0) (𝓝 0) := by
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (μ.restrict Ω)) := by
    rw [← domCylinderMeasure_eq_prod]; exact h.integrable_u
  have hu0 : Integrable (fun z : ℝ × E => u0 z.2)
      ((volume.restrict (Ioo 0 T)).prod (μ.restrict Ω)) := by
    have := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod
      h.integrable_u0
    simpa using this
  have hG : Integrable (fun t => ∫ x, |u (t, x) - u0 x| ∂μ.restrict Ω)
      (volume.restrict (Ioo 0 T)) :=
    (hu'.sub hu0).norm.integral_prod_left
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) ?_ (domBV_tendsto_variation_Iic hC h)
  · by_cases hr : 0 ≤ r
    · exact mul_nonneg (inv_nonneg.2 hr) (setIntegral_nonneg measurableSet_Ioc fun t _ =>
        integral_nonneg fun x => abs_nonneg _)
    · have hr' : r < 0 := not_le.1 hr
      simp [Ioc_eq_empty (not_lt.2 hr'.le)]
  · filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hsub : Ioc 0 r ⊆ Ioo 0 T := Ioc_subset_Ioo_right hr.2
    have hGi : IntegrableOn (fun t => ∫ x, |u (t, x) - u0 x| ∂μ.restrict Ω) (Ioc 0 r) :=
      hG.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioc 0 r)),
        ∫ x, |u (t, x) - u0 x| ∂μ.restrict Ω ≤
          (τ.variation (Prod.fst ⁻¹' Iic r)).toReal := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h.l1_initial_ae hC hbdd),
        ae_restrict_mem measurableSet_Ioc] with t ht htm
      refine ht.2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
      exact preimage_mono (Iic_subset_Iic.2 htm.2)
    have hgi : IntegrableOn (fun _ : ℝ => (τ.variation (Prod.fst ⁻¹' Iic r)).toReal) (Ioc 0 r) :=
      integrableOn_const (by simp)
    have h1 := setIntegral_mono_ae_restrict hGi hgi hbound
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.1.le, sub_zero, smul_eq_mul] at h1
    calc r⁻¹ * ∫ t in Ioc 0 r, ∫ x, |u (t, x) - u0 x| ∂μ.restrict Ω
        ≤ r⁻¹ * (r * (τ.variation (Prod.fst ⁻¹' Iic r)).toReal) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr.1.le)
      _ = (τ.variation (Prod.fst ⁻¹' Iic r)).toReal := by
          field_simp [hr.1.ne']

/-- **Averaged strong convergence at the terminal time.**
`r⁻¹ ∫_{T-r}^T ‖u(t,·) - uEnd‖_{L¹(Ω)} dt → 0` as `r → 0+`. -/
theorem tendsto_L1_terminal (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (hT : 0 < T) (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Ico (T - r) T, ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω)
      (𝓝[>] 0) (𝓝 0) := by
  have hu' : Integrable u ((volume.restrict (Ioo 0 T)).prod (μ.restrict Ω)) := by
    rw [← domCylinderMeasure_eq_prod]; exact h.integrable_u
  have hu0 : Integrable (fun z : ℝ × E => uEnd z.2)
      ((volume.restrict (Ioo 0 T)).prod (μ.restrict Ω)) := by
    have := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 T))).mul_prod
      h.integrable_uEnd
    simpa using this
  have hG : Integrable (fun t => ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω)
      (volume.restrict (Ioo 0 T)) :=
    (hu'.sub hu0).norm.integral_prod_left
  refine squeeze_zero' (Eventually.of_forall fun r => ?_) ?_ (domBV_tendsto_variation_Ici hC h)
  · by_cases hr : 0 ≤ r
    · exact mul_nonneg (inv_nonneg.2 hr) (setIntegral_nonneg measurableSet_Ico fun t _ =>
        integral_nonneg fun x => abs_nonneg _)
    · have hr' : r < 0 := not_le.1 hr
      simp [Ico_eq_empty (not_lt.2 (by linarith : T ≤ T - r))]
  · filter_upwards [Ioo_mem_nhdsGT hT] with r hr
    have hsub : Ico (T - r) T ⊆ Ioo 0 T := fun t ht => ⟨by linarith [ht.1, hr.2], ht.2⟩
    have hGi : IntegrableOn (fun t => ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω) (Ico (T - r) T) :=
      hG.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hbound : ∀ᵐ t ∂(volume.restrict (Ico (T - r) T)),
        ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω ≤
          (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h.l1_terminal_ae hC hbdd),
        ae_restrict_mem measurableSet_Ico] with t ht htm
      refine ht.2.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
      exact preimage_mono (Ici_subset_Ici.2 htm.1)
    have hgi : IntegrableOn (fun _ : ℝ => (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal)
        (Ico (T - r) T) := integrableOn_const (by simp)
    have h1 := setIntegral_mono_ae_restrict hGi hgi hbound
    rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith [hr.1]), sub_sub_cancel,
      smul_eq_mul] at h1
    calc r⁻¹ * ∫ t in Ico (T - r) T, ∫ x, |u (t, x) - uEnd x| ∂μ.restrict Ω
        ≤ r⁻¹ * (r * (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr.1.le)
      _ = (τ.variation (Prod.fst ⁻¹' Ici (T - r))).toReal := by
          field_simp [hr.1.ne']


end HasDomBV

/-! ### Bounds for the time traces -/

/-- **Averaging a pointwise bound.** If `A₀ ≤ A(t) + V` for almost every `t ∈ (0,T)`, then
`A₀ ≤ T⁻¹ ∫₀ᵀ A + V`. -/
theorem domBV_le_average_add {T A0 V : ℝ} (hT : 0 < T) {A : ℝ → ℝ}
    (hA : Integrable A (volume.restrict (Ioo (0 : ℝ) T)))
    (hpt : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), A0 ≤ A t + V) :
    A0 ≤ (∫ t in Ioo (0 : ℝ) T, A t) / T + V := by
  have h1 : ∫ _ in Ioo (0 : ℝ) T, A0 ≤ ∫ t in Ioo (0 : ℝ) T, (A t + V) :=
    integral_mono_ae (integrable_const A0) (hA.add (integrable_const V)) hpt
  rw [integral_add hA (integrable_const V), setIntegral_const, setIntegral_const,
    Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul, smul_eq_mul] at h1
  rw [div_add' _ _ _ hT.ne', le_div_iff₀ hT]
  linarith

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ}

/-- **The `L¹` bound of the initial trace.** `‖u0‖_{L¹(Ω)} ≤ ‖u‖_{L¹(Q)} / T + |τ|(Q)`.
Mirrors the box bound used in the rectangular proof: it follows from `l1_initial_ae` by
averaging `‖u0‖ ≤ ‖u(t,·)‖ + ‖u(t,·) - u0‖` over `t ∈ (0,T)`. -/
theorem initial_L1_le (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∫ x in Ω, |u0 x| ∂μ ≤
      (∫ z, |u z| ∂domCylinderMeasure Ω μ T) / T + (τ.variation univ).toReal := by
  have iu : Integrable (fun z => |u z|)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (μ.restrict Ω)) := by
    rw [← domCylinderMeasure_eq_prod]; exact h.integrable_u.abs
  have hQ : ∫ z, |u z| ∂domCylinderMeasure Ω μ T =
      ∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, |u (t, x)| ∂μ := by
    rw [domCylinderMeasure_eq_prod, integral_prod _ iu]
  rw [hQ]
  refine domBV_le_average_add hT iu.integral_prod_left ?_
  filter_upwards [h.l1_initial_ae hC hbdd] with t ht
  obtain ⟨hi, hb⟩ := ht
  have hu : Integrable (fun x => u (t, x)) (μ.restrict Ω) := by
    exact (hi.add h.integrable_u0).congr (Eventually.of_forall fun x => by simp)
  have h1 : ∫ x in Ω, |u0 x| ∂μ ≤ (∫ x in Ω, |u (t, x)| ∂μ) + ∫ x in Ω, |u (t, x) - u0 x| ∂μ := by
    rw [← integral_add hu.abs hi.abs]
    refine integral_mono h.integrable_u0.abs (hu.abs.add hi.abs) fun x => ?_
    simp only
    have := abs_sub_abs_le_abs_sub (u0 x) (u (t, x))
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm (u0 x) (u (t, x)), abs_nonneg (u0 x)]
  have h2 : (τ.variation (Prod.fst ⁻¹' Iic t)).toReal ≤ (τ.variation univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  linarith

/-- **The `L¹` bound of the terminal trace.** `‖uEnd‖_{L¹(Ω)} ≤ ‖u‖_{L¹(Q)} / T + |τ|(Q)`. -/
theorem terminal_L1_le (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∫ x in Ω, |uEnd x| ∂μ ≤
      (∫ z, |u z| ∂domCylinderMeasure Ω μ T) / T + (τ.variation univ).toReal := by
  have iu : Integrable (fun z => |u z|)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (μ.restrict Ω)) := by
    rw [← domCylinderMeasure_eq_prod]; exact h.integrable_u.abs
  have hQ : ∫ z, |u z| ∂domCylinderMeasure Ω μ T =
      ∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, |u (t, x)| ∂μ := by
    rw [domCylinderMeasure_eq_prod, integral_prod _ iu]
  rw [hQ]
  refine domBV_le_average_add hT iu.integral_prod_left ?_
  filter_upwards [h.l1_terminal_ae hC hbdd] with t ht
  obtain ⟨hi, hb⟩ := ht
  have hu : Integrable (fun x => u (t, x)) (μ.restrict Ω) := by
    exact (hi.add h.integrable_uEnd).congr (Eventually.of_forall fun x => by simp)
  have h1 : ∫ x in Ω, |uEnd x| ∂μ ≤
      (∫ x in Ω, |u (t, x)| ∂μ) + ∫ x in Ω, |u (t, x) - uEnd x| ∂μ := by
    rw [← integral_add hu.abs hi.abs]
    refine integral_mono h.integrable_uEnd.abs (hu.abs.add hi.abs) fun x => ?_
    simp only
    have := abs_sub_abs_le_abs_sub (uEnd x) (u (t, x))
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm (uEnd x) (u (t, x)), abs_nonneg (uEnd x)]
  have h2 : (τ.variation (Prod.fst ⁻¹' Ici t)).toReal ≤ (τ.variation univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  linarith

end HasDomBV

end Traces

end

end AnalysisBase.BoundedVariation
