/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeakMollify
import AnalysisBase.Sobolev.OpenWeakSobolev

/-!
# Calculus rules for weak derivatives on an open set: `C¹` tests and products

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `U ⊆ E`
open, and `HasWeakDerivOn μ U u g`.

* `HasWeakDerivOn.integral_by_parts_C1`: the integration by parts identity defining the weak
  derivative holds for every test function of class `C¹` (not only `C^∞`) with compact support in
  `U`. The proof mollifies `u` locally (`exists_smooth_approx`), integrates by parts for the smooth
  approximations and passes to the limit in `L¹`.
* `HasWeakDerivOn.mul_contDiffOn`: the **product rule** with a function `ψ` of class `C¹` on `U`:
  `D(ψ u) = ψ g + u Dψ`.
-/

open MeasureTheory Filter Set Topology Metric ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U V : Set E}
  {u w : E → ℝ} {g h : E → E →L[ℝ] ℝ}

/-- Integration by parts over the whole space for a `C¹` function and a compactly supported `C¹`
function. -/
theorem integral_mul_fderiv_of_contDiff {f φ : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : E) :
    ∫ x, f x * fderiv ℝ φ x v ∂μ = -∫ x, fderiv ℝ f x v * φ x ∂μ := by
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ φ x v := hc.fderiv_apply (𝕜 := ℝ) v
  have hdf : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) ?_ ?_ ?_
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
  · exact (hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul hdφ).integrable_of_hasCompactSupport hdc.mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left

theorem tsupport_fderiv_apply_subset_of {φ : E → ℝ} (v : E) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ))
  exact support_fderiv_subset ℝ fun h0 => hx (by simp [h0])

/-- **Integration by parts against `C¹` tests.** If `u` has weak derivative `g` on `U`, then
`∫_U u ∂_vφ = -∫_U (g · v) φ` for every `φ` of class `C¹` with compact support inside `U`. -/
theorem HasWeakDerivOn.integral_by_parts_C1 (hU : IsOpen U) (h : HasWeakDerivOn μ U u g)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (v : E) :
    ∫ x in U, u x * fderiv ℝ φ x v ∂μ = -∫ x in U, g x v * φ x ∂μ := by
  obtain ⟨δ, -, hδ, -, -, -, -, hVc, hVU⟩ := exists_cutoff hU hc hs
  obtain ⟨χ, N, -, -, -, -, hsmooth, -, h4, h5⟩ :=
    exists_smooth_approx hU h (V := thickening δ (tsupport φ)) isOpen_thickening hVc hVU
  set V := thickening δ (tsupport φ) with hV
  have hVo : IsOpen V := isOpen_thickening
  have hVU' : V ⊆ U := subset_closure.trans hVU
  have hφV : tsupport φ ⊆ V := self_subset_thickening hδ _
  set w : ℕ → E → ℝ := fun n => mol μ n ⋆[lsmul ℝ ℝ, μ] fun x => χ x * u x with hw
  have hzero : ∀ x, x ∉ tsupport φ → φ x = 0 ∧ fderiv ℝ φ x v = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, IsTestOn.fderiv_apply_eq_zero hx v⟩
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ φ x v := hc.fderiv_apply (𝕜 := ℝ) v
  have hdt : tsupport (fun x => fderiv ℝ φ x v) ⊆ V :=
    (tsupport_fderiv_apply_subset_of v).trans hφV
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hsmooth n).of_le (by simp)
  have hint : ∀ n, ∫ x in V, w n x * fderiv ℝ φ x v ∂μ =
      -∫ x in V, fderiv ℝ (w n) x v * φ x ∂μ := by
    intro n
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := V),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
    · exact integral_mul_fderiv_of_contDiff (hw1 n) hφ hc v
    · intro x hx
      simp [(hzero x fun h' => hx (hφV h')).1]
    · intro x hx
      simp [(hzero x fun h' => hx (hφV h')).2]
  have L1 : Tendsto (fun n => ∫ x in V, w n x * fderiv ℝ φ x v ∂μ) atTop
      (𝓝 (∫ x in V, u x * fderiv ℝ φ x v ∂μ)) :=
    tendsto_setIntegral_mul_of_tendsto_eLpNorm hVo le_rfl
      (fun n => (hsmooth n).continuous.continuousOn.locallyIntegrableOn hVo.measurableSet)
      (h.1.mono_set hVU') h4 hdφ hdc hdt
  have L2 : Tendsto (fun n => ∫ x in V, fderiv ℝ (w n) x v * φ x ∂μ) atTop
      (𝓝 (∫ x in V, g x v * φ x ∂μ)) := by
    refine tendsto_setIntegral_mul_of_tendsto_eLpNorm hVo le_rfl
      (f := fun n x => fderiv ℝ (w n) x v) (F := fun x => g x v) (fun n => ?_)
      ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp (h.2.1.mono_set hVU'))
      (h5 v) hφ.continuous hc (hφV.trans (subset_refl _))
    exact (((hsmooth n).continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn.locallyIntegrableOn hVo.measurableSet
  have hlim : ∫ x in V, u x * fderiv ℝ φ x v ∂μ = -∫ x in V, g x v * φ x ∂μ :=
    tendsto_nhds_unique (L1.congr hint) L2.neg
  have e1 : ∫ x in U, u x * fderiv ℝ φ x v ∂μ = ∫ x in V, u x * fderiv ℝ φ x v ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU' fun x hx => by
      simp [(hzero x fun h' => hx.2 (hφV h')).2]
  have e2 : ∫ x in U, g x v * φ x ∂μ = ∫ x in V, g x v * φ x ∂μ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU' fun x hx => by
      simp [(hzero x fun h' => hx.2 (hφV h')).1]
  rw [e1, e2, hlim]

/-! ### Product with a `C¹` function -/

/-- The product of a function `ψ` of class `C¹` on `U` with a `C¹` function `φ` with compact
support in `U`, extended by zero outside `U`, is `C¹` with compact support in `U`, and has the
Leibniz derivative at the points of `U`. -/
theorem contDiff_indicator_mul (hU : IsOpen U) {ψ φ : E → ℝ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ContDiff ℝ 1 (U.indicator fun x => ψ x * φ x) ∧
      HasCompactSupport (U.indicator fun x => ψ x * φ x) ∧
      tsupport (U.indicator fun x => ψ x * φ x) ⊆ U ∧
      ∀ x ∈ U, ∀ v, fderiv ℝ (U.indicator fun x => ψ x * φ x) x v =
        fderiv ℝ ψ x v * φ x + ψ x * fderiv ℝ φ x v := by
  set w : E → ℝ := U.indicator fun x => ψ x * φ x with hw
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφ.differentiable one_ne_zero) x
  have hw0 : ∀ x, x ∉ U → w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    intro x hx
    have hxt : x ∉ tsupport φ := fun h => hx (hs h)
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
    by_cases hyU : y ∈ U
    · have : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hw, hyU, this]
    · simp [hw, hyU]
  have hwU : ∀ x ∈ U, w =ᶠ[𝓝 x] fun y => ψ y * φ y := by
    intro x hx
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [hw, hy]
  have hwc : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hψ.contDiffAt (hU.mem_nhds hx)).mul hφ.contDiffAt).congr_of_eventuallyEq (hwU x hx)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hw0 x hx)
  have hwsupp : HasCompactSupport w := by
    refine hc.mono' fun x hx => subset_tsupport _ ?_
    intro h0
    exact hx (by simp [hw, h0])
  refine ⟨hwc, hwsupp, ?_, fun x hx v => ?_⟩
  · refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)).trans hs
    exact subset_tsupport _ fun h0 => hx (by simp [hw, h0])
  · have hud : DifferentiableAt ℝ ψ x := (hψ.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx)
    have h1 := (hud.hasFDerivAt.mul (hφd x).hasFDerivAt).congr_of_eventuallyEq (hwU x hx)
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- **Product rule.** If `u` has weak derivative `g` on `U` and `ψ` is of class `C¹` on `U`, then
`ψ u` has weak derivative `ψ g + u Dψ`. -/
theorem HasWeakDerivOn.mul_contDiffOn (hU : IsOpen U) (h : HasWeakDerivOn μ U u g) {ψ : E → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ U) :
    HasWeakDerivOn μ U (fun x => ψ x * u x) (fun x => ψ x • g x + u x • fderiv ℝ ψ x) := by
  have hψc : ContinuousOn ψ U := hψ.continuousOn
  have hdψc : ContinuousOn (fun x => fderiv ℝ ψ x) U :=
    hψ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdψv : ∀ v, ContinuousOn (fun x => fderiv ℝ ψ x v) U := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hdψc
  have hloc1 : LocallyIntegrableOn (fun x => ψ x * u x) U μ :=
    h.1.continuousOn_mul hψc hU.isLocallyClosed
  refine ⟨hloc1, (h.2.1.continuousOn_smul hU.isLocallyClosed hψc).add
    (h.1.smul_continuousOn hU.isLocallyClosed hdψc), fun φ hφ v => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  obtain ⟨hwc, hwsupp, hws, hwd⟩ := contDiff_indicator_mul hU hψ hφ1 hφ.2.1 hφ.2.2
  have hbp := h.integral_by_parts_C1 hU hwc hwsupp hws v
  have hgv : LocallyIntegrableOn (fun x => g x v) U μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp h.2.1
  -- the three integrable pieces
  have a1 : IntegrableOn (fun x => (fderiv ℝ ψ x v * u x) * φ x) U μ :=
    integrableOn_mul_of_support hU (h.1.continuousOn_mul (hdψv v) hU.isLocallyClosed)
      hφ.continuous hφ.2.1 hφ.2.2
  have a2 : IntegrableOn (fun x => (ψ x * u x) * fderiv ℝ φ x v) U μ :=
    integrableOn_mul_of_support hU hloc1 (hφ.continuous_fderiv_apply v)
      (hφ.hasCompactSupport_fderiv_apply v) (hφ.tsupport_fderiv_apply_subset v)
  have a3 : IntegrableOn (fun x => (ψ x * g x v) * φ x) U μ :=
    integrableOn_mul_of_support hU (hgv.continuousOn_mul hψc hU.isLocallyClosed)
      hφ.continuous hφ.2.1 hφ.2.2
  have e1 : ∫ x in U, u x * fderiv ℝ (U.indicator fun x => ψ x * φ x) x v ∂μ =
      ∫ x in U, ((fderiv ℝ ψ x v * u x) * φ x + (ψ x * u x) * fderiv ℝ φ x v) ∂μ :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by
      simp only [hwd x hx v]; ring
  have e2 : ∫ x in U, g x v * (U.indicator fun x => ψ x * φ x) x ∂μ =
      ∫ x in U, (ψ x * g x v) * φ x ∂μ :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by
      simp only [indicator_of_mem hx]; ring
  rw [e1, e2, integral_add a1 a2] at hbp
  have e3 : ∫ x in U, (ψ x • g x + u x • fderiv ℝ ψ x) v * φ x ∂μ =
      ∫ x in U, ((ψ x * g x v) * φ x + (fderiv ℝ ψ x v * u x) * φ x) ∂μ :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [e3, integral_add a3 a1]
  linarith

end

end AnalysisBase.Sobolev.OpenWeak
