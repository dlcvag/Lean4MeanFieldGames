/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.OpenWeak

/-!
# Lipschitz functions have their gradient as weak derivative

On a finite-dimensional real normed space `E` with an additive Haar measure `μ`, a Lipschitz
function `u : E → ℝ` is differentiable almost everywhere (Rademacher's theorem,
`LipschitzWith.ae_differentiableAt`) and, for every open `U`, `fderiv ℝ u` is its weak derivative
on `U` (`hasWeakDerivOn_of_lipschitzWith`). More generally this holds if `u` is only locally
Lipschitz on `U` (`hasWeakDerivOn_of_locallyLipschitzOn`): near the (compact) support of a test
function `u` agrees with a globally Lipschitz function (McShane extension).

The integration by parts is the one of Mathlib for Lipschitz functions
(`LipschitzWith.integral_lineDeriv_mul_eq`, proved by difference quotients and dominated
convergence).
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U : Set E} {u : E → ℝ}

/-- A locally Lipschitz function on a open set is, near any compact subset, the restriction of a
globally Lipschitz function. -/
theorem exists_lipschitzWith_eqOn_nhds (hU : IsOpen U) (hu : LocallyLipschitzOn U u) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (C : ℝ≥0) (ũ : E → ℝ) (W : Set E), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ LipschitzWith C ũ ∧
      EqOn u ũ W := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hcpt : IsCompact (Metric.cthickening δ K) := hK.cthickening
  obtain ⟨C, hC⟩ := (hu.mono hsub).exists_lipschitzOnWith_of_compact hcpt
  obtain ⟨ũ, hũ, heq⟩ := hC.extend_real
  refine ⟨C, ũ, Metric.thickening δ K, Metric.isOpen_thickening, Metric.self_subset_thickening hδ K,
    (Metric.thickening_subset_cthickening δ K).trans hsub, hũ, fun x hx => ?_⟩
  exact heq (Metric.thickening_subset_cthickening δ K hx)

/-- The a.e. derivative of a Lipschitz function is bounded and measurable, hence locally
integrable. -/
theorem locallyIntegrable_fderiv_of_lipschitzWith {C : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith C f) :
    LocallyIntegrable (fun x => fderiv ℝ f x) μ := by
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ f x) μ :=
    (measurable_fderiv ℝ f).aestronglyMeasurable
  have : MemLp (fun x => fderiv ℝ f x) ∞ μ :=
    memLp_top_of_bound hm C (ae_of_all _ fun x => norm_fderiv_le_of_lipschitz ℝ hf)
  exact this.locallyIntegrable le_top

/-- **Integration by parts for a globally Lipschitz function** against a `C¹` function with
compact support, over the whole space. -/
theorem integral_mul_fderiv_of_lipschitzWith {C : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith C f)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : E) :
    ∫ x, f x * fderiv ℝ φ x v ∂μ = -∫ x, fderiv ℝ f x v * φ x ∂μ := by
  obtain ⟨D, hD⟩ : ∃ D, LipschitzWith D φ := hφ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h := hf.integral_lineDeriv_mul_eq (μ := μ) hD hc v
  have hae : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := hf.ae_differentiableAt
  have h1 : ∫ x, lineDeriv ℝ f x v * φ x ∂μ = ∫ x, fderiv ℝ f x v * φ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have h2 : ∫ x, lineDeriv ℝ φ x (-v) * f x ∂μ = -∫ x, f x * fderiv ℝ φ x v ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hd : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero).differentiableAt
    simp only
    rw [hd.lineDeriv_eq_fderiv, map_neg]
    ring
  rw [h1, h2] at h
  linarith

/-- **A locally Lipschitz function has `fderiv` as weak derivative** (Rademacher). -/
theorem hasWeakDerivOn_of_locallyLipschitzOn (hU : IsOpen U) (hu : LocallyLipschitzOn U u) :
    HasWeakDerivOn μ U u (fun x => fderiv ℝ u x) := by
  have hloc1 : LocallyIntegrableOn u U μ := hu.continuousOn.locallyIntegrableOn hU.measurableSet
  have hloc2 : LocallyIntegrableOn (fun x => fderiv ℝ u x) U μ := by
    intro x hx
    obtain ⟨C, ũ, W, hW, hxW, hWU, hũ, heq⟩ :=
      exists_lipschitzWith_eqOn_nhds hU hu (isCompact_singleton (x := x)) (by simpa using hx)
    have hxW' : x ∈ W := hxW rfl
    have hfd : ∀ y ∈ W, fderiv ℝ u y = fderiv ℝ ũ y := fun y hy =>
      (eventuallyEq_of_mem (hW.mem_nhds hy) heq).fderiv_eq
    obtain ⟨s, hs, hsint⟩ := (locallyIntegrable_fderiv_of_lipschitzWith (μ := μ) hũ) x
    have hmem : interior s ∩ W ∈ 𝓝 x := Filter.inter_mem (interior_mem_nhds.2 hs)
      (hW.mem_nhds hxW')
    refine ⟨interior s ∩ W, mem_nhdsWithin_of_mem_nhds hmem, ?_⟩
    have hint : IntegrableOn (fun y => fderiv ℝ ũ y) (interior s ∩ W) μ :=
      hsint.mono_set (inter_subset_left.trans interior_subset)
    exact hint.congr_fun (fun y hy => (hfd y hy.2).symm) (isOpen_interior.inter hW).measurableSet
  refine ⟨hloc1, hloc2, fun φ hφ v => ?_⟩
  obtain ⟨C, ũ, W, hW, hKW, hWU, hũ, heq⟩ :=
    exists_lipschitzWith_eqOn_nhds hU hu hφ.2.1 hφ.2.2
  have hfd : ∀ y ∈ W, fderiv ℝ u y = fderiv ℝ ũ y := fun y hy =>
    (eventuallyEq_of_mem (hW.mem_nhds hy) heq).fderiv_eq
  have hmain := integral_mul_fderiv_of_lipschitzWith (μ := μ) hũ (hφ.1.of_le (by simp)) hφ.2.1 v
  have e1 : ∫ x in U, u x * fderiv ℝ φ x v ∂μ = ∫ x, ũ x * fderiv ℝ φ x v ∂μ := by
    refine (setIntegral_congr_fun hU.measurableSet fun x _ => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    · show u x * fderiv ℝ φ x v = ũ x * fderiv ℝ φ x v
      by_cases hxK : x ∈ tsupport φ
      · simp only [heq (hKW hxK)]
      · simp [IsTestOn.fderiv_apply_eq_zero hxK v]
    · have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp [IsTestOn.fderiv_apply_eq_zero this v]
  have e2 : ∫ x in U, fderiv ℝ u x v * φ x ∂μ = ∫ x, fderiv ℝ ũ x v * φ x ∂μ := by
    refine (setIntegral_congr_fun hU.measurableSet fun x _ => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    · show fderiv ℝ u x v * φ x = fderiv ℝ ũ x v * φ x
      by_cases hxK : x ∈ tsupport φ
      · simp only [hfd x (hKW hxK)]
      · simp [image_eq_zero_of_notMem_tsupport hxK]
    · have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp [image_eq_zero_of_notMem_tsupport this]
  rw [e1, e2, hmain]

/-- **A Lipschitz function has `fderiv` as weak derivative** on every open set. -/
theorem hasWeakDerivOn_of_lipschitzWith {C : ℝ≥0} (hU : IsOpen U) (hu : LipschitzWith C u) :
    HasWeakDerivOn μ U u (fun x => fderiv ℝ u x) :=
  hasWeakDerivOn_of_locallyLipschitzOn hU hu.locallyLipschitz.locallyLipschitzOn

end

end AnalysisBase.Sobolev.OpenWeak
