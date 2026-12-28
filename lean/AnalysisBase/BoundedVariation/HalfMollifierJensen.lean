/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Jensen's inequality against a probability kernel

`eq:hjb-upsilon_n.cxty.upper-bound` of Gomes-Üçer (`main.tex` 2414-2420) is Jensen's inequality
for the convex function `p ↦ H(z, p, μ(z))` against the probability density `K(·; z)`:

`Φ(∫ k g dν) ≤ ∫ k Φ(g) dν` for `Φ` convex and continuous, `k ≥ 0` measurable with `∫ k = 1`,
whenever `k g` and `k Φ(g)` are integrable.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- **Jensen's inequality for a probability density** `k` with respect to `ν`. -/
theorem jensen_weighted {X : Type*} [MeasurableSpace X] {ν : Measure X} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) (hΦc : Continuous Φ) {k : X → ℝ} (hk0 : ∀ x, 0 ≤ k x)
    (hkm : Measurable k) (hk1 : ∫ x, k x ∂ν = 1) (hki : Integrable k ν) {g : X → E}
    (hgm : AEStronglyMeasurable g ν) (hgi : Integrable (fun x => k x • g x) ν)
    (hΦi : Integrable (fun x => k x * Φ (g x)) ν) :
    Φ (∫ x, k x • g x ∂ν) ≤ ∫ x, k x * Φ (g x) ∂ν := by
  set f : X → ℝ≥0 := fun x => (k x).toNNReal with hf
  have hfm : Measurable f := hkm.real_toNNReal
  have hfk : ∀ x, (f x : ℝ) = k x := fun x => Real.coe_toNNReal _ (hk0 x)
  set μ : Measure X := ν.withDensity (fun x => (f x : ℝ≥0∞)) with hμ
  have hμuniv : μ univ = 1 := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have : ∫⁻ x, (f x : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ x, k x ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hki (Eventually.of_forall hk0)]
      refine lintegral_congr fun x => ?_
      rw [← hfk x, ENNReal.ofReal_coe_nnreal]
    rw [this, hk1, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure μ := ⟨hμuniv⟩
  have hintE : ∀ h : X → E, (∫ x, h x ∂μ) = ∫ x, k x • h x ∂ν := by
    intro h
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, hfk]
  have hintR : ∀ h : X → ℝ, (∫ x, h x ∂μ) = ∫ x, k x * h x ∂ν := by
    intro h
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, hfk, smul_eq_mul]
  have hgμ : Integrable g μ := by
    rw [hμ, integrable_withDensity_iff_integrable_smul hfm]
    refine hgi.congr (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, hfk]
  have hΦμ : Integrable (Φ ∘ g) μ := by
    rw [hμ, integrable_withDensity_iff_integrable_smul hfm]
    refine hΦi.congr (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, hfk, Function.comp, smul_eq_mul]
  have := hΦ.map_integral_le hΦc.continuousOn isClosed_univ
    (Eventually.of_forall fun x => mem_univ _) hgμ hΦμ
  rw [hintE g, hintR (fun x => Φ (g x))] at this
  exact this

end

end AnalysisBase.BoundedVariation
