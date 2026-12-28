/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVDefs

/-!
# Measures and functions determined by smooth compactly supported tests

Two statements used for the uniqueness of the witnesses of `HasBoxBV`, on a finite-dimensional
real normed space `X` with an additive Haar measure.

* `boxBV_exists_smooth_approx`: a continuous function with compact support inside an open set `U`
  is a uniform limit of smooth functions with compact support inside `U` (mollification).
* `boxBV_measure_eq_of_smooth_tests`: two finite measures carried by an open set `U` that have the
  same integral against every smooth function with compact support in `U` are equal (Riesz
  uniqueness for `C_c(X)`, after a cutoff and a mollification).
* `boxBV_ae_zero_of_smooth_tests`: an integrable function on `U` whose integral against every such
  test vanishes is zero almost everywhere on `U` (Mathlib's fundamental lemma, in the form with the
  restricted measure).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

section Approx

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Mollification.** A continuous function with compact support inside an open set `U` is a
uniform limit of smooth functions with compact support inside `U`. -/
theorem boxBV_exists_smooth_approx {U : Set X} (hU : IsOpen U) {F : X → ℝ} (hF : Continuous F)
    (hc : HasCompactSupport F) (hFU : tsupport F ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : X → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      ∀ x, |ψ x - F x| ≤ ε := by
  let μ : Measure X := Measure.addHaar
  obtain ⟨r0, hr0, hr0U⟩ := hc.isCompact.exists_cthickening_subset_open hU hFU
  have hunif : UniformContinuous F :=
    hF.uniformContinuous_of_tendsto_cocompact hc.is_zero_at_infty
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set R : ℝ := min r0 δ with hR
  have hRpos : 0 < R := lt_min hr0 hδ
  let φ : ContDiffBump (0 : X) := ⟨R / 2, R, half_pos hRpos, half_lt_self hRpos⟩
  refine ⟨(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F : X → ℝ),
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hF.locallyIntegrable), ?_, ?_, fun x => ?_⟩
  · exact φ.hasCompactSupport_normed.convolution _ hc
  · have hsub : Function.support (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F) ⊆
        cthickening r0 (tsupport F) := by
      refine (support_convolution_subset _).trans ?_
      rintro _ ⟨y, hy, z, hz, rfl⟩
      rw [φ.support_normed_eq] at hy
      refine mem_cthickening_of_dist_le (y + z) z r0 (tsupport F) (subset_tsupport F hz) ?_
      have h1 : ‖y‖ < R := by simpa using hy
      rw [dist_eq_norm, add_sub_cancel_right]
      exact h1.le.trans (min_le_left _ _)
    exact (closure_minimal hsub isClosed_cthickening).trans hr0U
  · have h := φ.dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := ε) hF.aestronglyMeasurable
      (fun y hy => ?_)
    · rw [← Real.dist_eq]; exact h
    · have : dist y x < δ := lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)
      exact (hFδ this).le

/-- **A continuous cutoff.** For a compact set `K` inside an open set `U` there is a continuous
function with values in `[0,1]`, equal to `1` on `K`, with compact support inside `U`. -/
theorem boxBV_exists_cutoff {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : X → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf1, hf0, hfc, hfI⟩ := exists_continuous_one_zero_of_isCompact hK
    (isOpen_thickening (δ := δ / 2) (E := K)).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (self_subset_thickening (half_pos hδ) K))
  refine ⟨f, f.continuous, hfc, ?_, fun x hx => hf1 hx, hfI⟩
  have hsub : Function.support f ⊆ thickening (δ / 2) K := by
    intro x hx
    by_contra hx'
    exact hx (hf0 hx')
  exact (closure_mono hsub).trans ((closure_thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by linarith) K).trans hδU))

/-- **Riesz uniqueness with smooth tests.** Two finite measures carried by an open set `U` with
the same integrals against all smooth functions with compact support in `U` are equal. -/
theorem boxBV_measure_eq_of_smooth_tests {U : Set X} (hU : IsOpen U) {P M : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure M] (hP : P Uᶜ = 0) (hM : M Uᶜ = 0)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, ψ x ∂P = ∫ x, ψ x ∂M) : P = M := by
  have hPreg : P.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure P
  have hMreg : M.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure M
  -- a quantitative vanishing criterion
  have vanish : ∀ d c : ℝ, 0 ≤ c → (∀ ε : ℝ, 0 < ε → d ≤ ε * c) → d ≤ 0 := by
    intro d c hc hd
    by_contra hpos
    push Not at hpos
    have h1 := hd (d / (2 * (c + 1))) (by positivity)
    have h2 : d / (2 * (c + 1)) * c < d := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- step A: one inequality for continuous functions with compact support inside `U`
  have stepA0 : ∀ F : X → ℝ, Continuous F → HasCompactSupport F → tsupport F ⊆ U →
      (∫ x, F x ∂P) - (∫ x, F x ∂M) ≤ 0 := by
    intro F hF hc hFU
    refine vanish _ (P.real univ + M.real univ)
      (add_nonneg measureReal_nonneg measureReal_nonneg) fun ε hε => ?_
    obtain ⟨ψ, hψ, hψc, hψU, hψF⟩ := boxBV_exists_smooth_approx hU hF hc hFU hε
    have hψi : Integrable ψ P := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hψi' : Integrable ψ M := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hFi : Integrable F P := hF.integrable_of_hasCompactSupport hc
    have hFi' : Integrable F M := hF.integrable_of_hasCompactSupport hc
    have e1 : |(∫ x, ψ x ∂P) - ∫ x, F x ∂P| ≤ ε * P.real univ := by
      rw [← integral_sub hψi hFi]
      have := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => ψ x - F x) (C := ε)
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψF x)
      simpa [Real.norm_eq_abs, mul_comm] using this
    have e2 : |(∫ x, ψ x ∂M) - ∫ x, F x ∂M| ≤ ε * M.real univ := by
      rw [← integral_sub hψi' hFi']
      have := norm_integral_le_of_norm_le_const (μ := M) (f := fun x => ψ x - F x) (C := ε)
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψF x)
      simpa [Real.norm_eq_abs, mul_comm] using this
    have h3 := h ψ hψ hψc hψU
    have h4 := (abs_le.mp e1).1
    have h5 := (abs_le.mp e2).2
    nlinarith
  have stepA : ∀ F : X → ℝ, Continuous F → HasCompactSupport F → tsupport F ⊆ U →
      ∫ x, F x ∂P = ∫ x, F x ∂M := by
    intro F hF hc hFU
    have k1 := stepA0 F hF hc hFU
    have k2 := stepA0 (fun x => -F x) hF.neg hc.neg
      (by rw [show (fun x => -F x) = -F from rfl, tsupport_neg]; exact hFU)
    simp only [integral_neg] at k2
    linarith
  -- step B: all continuous functions with compact support
  have stepB0 : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      (∫ x, f x ∂P) - (∫ x, f x ∂M) ≤ 0 := by
    intro f hfc hfs
    obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hfc
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hfP : Integrable f P := hfc.integrable_of_hasCompactSupport hfs
    have hfM : Integrable f M := hfc.integrable_of_hasCompactSupport hfs
    have hUfin : (P + M) U ≠ ⊤ := measure_ne_top _ _
    have step : ∀ ε : ℝ, 0 < ε → (∫ x, f x ∂P) - (∫ x, f x ∂M) ≤ 2 * C * ε := by
      intro ε hε
      obtain ⟨K, hKU, hKc, hKlt⟩ := hU.measurableSet.exists_isCompact_lt_add (μ := P + M) hUfin
        (ε := ENNReal.ofReal ε) (by simpa using hε)
      obtain ⟨χ, hχc, hχs, hχU, hχ1, hχI⟩ := boxBV_exists_cutoff hU hKc hKU
      have hFc : Continuous fun x => f x * χ x := hfc.mul hχc
      have hFs : HasCompactSupport fun x => f x * χ x := hχs.mul_left
      have hFU : tsupport (fun x => f x * χ x) ⊆ U :=
        (tsupport_mul_subset_right (f := f) (g := χ)).trans hχU
      have hA := stepA _ hFc hFs hFU
      have hfχP : Integrable (fun x => f x * χ x) P := hFc.integrable_of_hasCompactSupport hFs
      have hfχM : Integrable (fun x => f x * χ x) M := hFc.integrable_of_hasCompactSupport hFs
      have hdiff : (P + M) (U \ K) ≤ ENNReal.ofReal ε := by
        rw [measure_sdiff hKU hKc.nullMeasurableSet (measure_ne_top _ _)]
        refine (ENNReal.sub_lt_of_lt_add (measure_mono hKU) ?_).le
        rw [add_comm (ENNReal.ofReal ε)]; exact hKlt
      have bound : ∀ ν : Measure X, [IsFiniteMeasure ν] → ν Uᶜ = 0 →
          ν (U \ K) ≤ ENNReal.ofReal ε → Integrable f ν →
          Integrable (fun x => f x * χ x) ν →
          |(∫ x, f x ∂ν) - ∫ x, f x * χ x ∂ν| ≤ C * ε := by
        intro ν _ hν hνK hfν hfχν
        rw [← integral_sub hfν hfχν]
        have hind : ∀ᵐ x ∂ν, ‖f x - f x * χ x‖ ≤ (U \ K).indicator (fun _ => C) x := by
          have hU' : ∀ᵐ x ∂ν, x ∈ U := by
            rw [ae_iff]; exact hν
          filter_upwards [hU'] with x hx
          by_cases hxK : x ∈ K
          · rw [hχ1 x hxK]
            simp [indicator_of_notMem (show x ∉ U \ K from fun hh => hh.2 hxK)]
          · rw [indicator_of_mem (show x ∈ U \ K from ⟨hx, hxK⟩)]
            have h0 := hχI x
            calc ‖f x - f x * χ x‖ = ‖f x‖ * |1 - χ x| := by
                  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
                  congr 1; ring
              _ ≤ C * 1 := by
                  have h1 : |1 - χ x| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
                  exact mul_le_mul (hC x) h1 (abs_nonneg _) hC0
              _ = C := mul_one _
        have := norm_integral_le_of_norm_le
          ((integrable_const C).indicator (hU.measurableSet.diff hKc.measurableSet)) hind
        calc |∫ x, (f x - f x * χ x) ∂ν| = ‖∫ x, (f x - f x * χ x) ∂ν‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, (U \ K).indicator (fun _ => C) x ∂ν := this
          _ = C * ν.real (U \ K) := by
              rw [integral_indicator (hU.measurableSet.diff hKc.measurableSet),
                setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ C * ε := by
              refine mul_le_mul_of_nonneg_left ?_ hC0
              have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hνK
              rwa [ENNReal.toReal_ofReal hε.le] at this
      have hPK : P (U \ K) ≤ ENNReal.ofReal ε :=
        (Measure.le_iff'.1 (Measure.le_add_right le_rfl) (U \ K)).trans hdiff
      have hMK : M (U \ K) ≤ ENNReal.ofReal ε :=
        (Measure.le_iff'.1 (Measure.le_add_left le_rfl) (U \ K)).trans hdiff
      have bP := bound P hP hPK hfP hfχP
      have bM := bound M hM hMK hfM hfχM
      have h1 := (abs_le.mp bP).2
      have h2 := (abs_le.mp bM).1
      linarith
    refine vanish _ (2 * C) (by positivity) fun ε hε => ?_
    have := step ε hε
    linarith
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have k1 := stepB0 f f.continuous f.hasCompactSupport
  have k2 := stepB0 (fun x => -f x) f.continuous.neg f.hasCompactSupport.neg
  simp only [integral_neg] at k2
  linarith

/-- **The fundamental lemma of the calculus of variations, with the restricted measure.** An
integrable function on an open set `U` whose integral against every smooth function with compact
support in `U` vanishes is zero almost everywhere on `U`. -/
theorem boxBV_ae_zero_of_smooth_tests {μ : Measure X} [μ.IsAddHaarMeasure] {U : Set X}
    (hU : IsOpen U) {f : X → ℝ} (hf : Integrable f (μ.restrict U))
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, ψ x * f x ∂μ = 0) : f =ᵐ[μ.restrict U] 0 := by
  have h1 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
    (IntegrableOn.locallyIntegrableOn hf) fun ψ hψ hc hs => by
      have hz : ∀ x ∉ U, ψ x • f x = 0 := fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      exact h ψ hψ hc hs
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [h1] with x hx hxU using hx hxU

/-- **A finite signed measure carried by an open set is determined by smooth tests.** Two finite
signed measures with zero variation outside `U` that have the same vector-measure integral against
every smooth function with compact support in `U` are equal. -/
theorem boxBV_signed_eq_of_smooth_tests {U : Set X} (hU : IsOpen U) {σ σ' : SignedMeasure X}
    (hσ : σ.variation Uᶜ = 0) (hσ' : σ'.variation Uᶜ = 0)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ᵛ x, ψ x ∂•σ = ∫ᵛ x, ψ x ∂•σ') : σ = σ' := by
  have hzero : ∀ (τ : SignedMeasure X), τ.variation Uᶜ = 0 → ∀ A : Set X, A ⊆ Uᶜ → τ A = 0 := by
    intro τ hτ A hA
    have h1 := VectorMeasure.enorm_measure_le_variation τ A
    have h2 : τ.variation A = 0 := le_antisymm
      ((measure_mono hA).trans hτ.le) bot_le
    rw [h2] at h1
    simpa using h1
  set ν : SignedMeasure X := σ - σ' with hν
  have hνvar : ν.variation Uᶜ = 0 :=
    boxBV_variation_eq_zero_of_forall ν hU.measurableSet.compl fun A _ hA => by
      simp [hν, hzero σ hσ A hA, hzero σ' hσ' A hA]
  have hint : ∀ (τ : SignedMeasure X) (ψ : X → ℝ), Continuous ψ → HasCompactSupport ψ →
      τ.Integrable ψ := fun τ ψ hψ hc => hψ.integrable_of_hasCompactSupport hc
  set j := ν.toJordanDecomposition with hj
  have hvar : ν.variation = j.posPart + j.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hP : j.posPart Uᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) Uᶜ).trans (by rw [← hvar, hνvar])) bot_le
  have hM : j.negPart Uᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) Uᶜ).trans (by rw [← hvar, hνvar])) bot_le
  have hPM : j.posPart = j.negPart := by
    refine boxBV_measure_eq_of_smooth_tests hU hP hM fun ψ hψ hc hs => ?_
    have h1 := integral_signed_eq_jordan ν (hint ν ψ hψ.continuous hc)
    have h2 : ∫ᵛ x, ψ x ∂•ν = 0 := by
      rw [hν, VectorMeasure.integral_sub_vectorMeasure (hint σ ψ hψ.continuous hc)
        (hint σ' ψ hψ.continuous hc), h ψ hψ hc hs, sub_self]
    linarith
  have : ν = 0 := by
    refine VectorMeasure.ext fun A hA => ?_
    rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real ν hA, ← hj, hPM]
    simp
  exact sub_eq_zero.mp this

/-- **A density against a finite measure is determined by smooth tests.** If `D ∈ L¹(ν)`, `ν` is
carried by an open set `V` and `∫ ψ D dν = 0` for every smooth `ψ` with compact support in `V`, then
`D = 0` `ν`-almost everywhere. -/
theorem boxBV_ae_zero_of_smooth_tests_measure {ν : Measure X} [IsFiniteMeasure ν] {D : X → ℝ}
    (hD : Integrable D ν) {V : Set X} (hV : IsOpen V) (hν : ν Vᶜ = 0)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ x, ψ x * D x ∂ν = 0) : D =ᵐ[ν] 0 := by
  set σ : SignedMeasure X := ν.withDensityᵥ D with hσ
  have hσ0 : σ = 0 := by
    refine boxBV_signed_eq_of_smooth_tests hV ?_ ?_ fun ψ hψ hc hs => ?_
    · refine boxBV_variation_eq_zero_of_forall σ hV.measurableSet.compl fun A hA hAS => ?_
      rw [hσ, withDensityᵥ_apply hD hA, Measure.restrict_eq_zero.mpr (measure_mono_null hAS hν)]
      simp
    · simp
    · obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ.continuous
      rw [hσ, boxBV_integral_withDensityᵥ_bounded hD hψ.continuous.aestronglyMeasurable (C := C)
        (Eventually.of_forall hC), h ψ hψ hc hs]
      simp
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s _ _ => hD.integrableOn)
    fun A hA _ => ?_
  have := congrArg (fun m : SignedMeasure X => m A) hσ0
  simpa [hσ, withDensityᵥ_apply hD hA] using this

end Approx

end

end AnalysisBase.BoundedVariation
