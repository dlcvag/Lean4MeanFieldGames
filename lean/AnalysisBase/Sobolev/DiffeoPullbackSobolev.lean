/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.DiffeoPullbackWeak

/-!
# `W^{1,p}` under `C¹` diffeomorphisms with bounded distortion

Let `Ψ` be a `C¹` diffeomorphism of `U` onto `V` (`C1DiffeoOn Ψ U V`) with `‖DΨ‖ ≤ M` and
`|det DΨ| ≥ c > 0` on `U`. Then the push-forward of `μ|_U` under `Ψ` is at most `c⁻¹ μ|_V`
(`C1DiffeoOn.map_restrict_le`), so for `1 ≤ p ≤ ∞`

* `‖f ∘ Ψ‖_{L^p(U)} ≤ c^{-1/p} ‖f‖_{L^p(V)}` (`C1DiffeoOn.eLpNorm_comp_le`), and
* `MemW1pOn μ V p u g → MemW1pOn μ U p (u ∘ Ψ) (g ∘ Ψ · DΨ)`, with
  `‖u ∘ Ψ‖_{L^p(U)} ≤ c^{-1/p} ‖u‖_{L^p(V)}` and
  `‖(g ∘ Ψ) DΨ‖_{L^p(U)} ≤ M c^{-1/p} ‖g‖_{L^p(V)}` (`MemW1pOn.comp_c1Diffeo`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.Sobolev.OpenWeak

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ψ : E → E} {U V : Set E} {u : E → ℝ} {g : E → E →L[ℝ] ℝ}

namespace C1DiffeoOn

/-- **Distortion bound for the push-forward measure.** If `|det DΨ| ≥ c > 0` on `U`, then
`Ψ_*(μ|_U) ≤ c⁻¹ • μ|_V`. -/
theorem map_restrict_le (h : C1DiffeoOn Ψ U V) {c : ℝ≥0} (hc : 0 < c)
    (hdet : ∀ x ∈ U, (c : ℝ) ≤ |(fderiv ℝ Ψ x).det|) :
    (μ.restrict U).map Ψ ≤ (c : ℝ≥0∞)⁻¹ • μ.restrict V := by
  have hae : AEMeasurable Ψ (μ.restrict U) :=
    h.continuousOn.aemeasurable h.isOpen_source.measurableSet
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable hae hA,
    Measure.restrict_apply' h.isOpen_source.measurableSet,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, inter_comm (Ψ ⁻¹' A) U]
  set S := U ∩ Ψ ⁻¹' A with hS
  have hSm : MeasurableSet S := h.measurableSet_inter_preimage hA
  have hSU : S ⊆ U := inter_subset_left
  have himg : Ψ '' S = A ∩ V := by
    rw [← h.image_eq, inter_comm]
    exact image_inter_preimage Ψ U A
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image μ hSm (h.hasFDerivWithinAt_aux hSU)
    (h.injOn.mono hSU)
  rw [himg] at h1
  have h2 : (c : ℝ≥0∞) * μ S ≤ μ (A ∩ V) := by
    rw [← h1, ← setLIntegral_const]
    refine setLIntegral_mono' hSm fun x hx => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hdet x (hSU hx))
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  calc μ (U ∩ Ψ ⁻¹' A) = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * μ S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]
    _ ≤ (c : ℝ≥0∞)⁻¹ * μ (A ∩ V) := mul_le_mul' le_rfl h2

/-- Strong measurability on `V` pulls back to `U`. -/
theorem aestronglyMeasurable_comp (h : C1DiffeoOn Ψ U V) {c : ℝ≥0} (hc : 0 < c)
    (hdet : ∀ x ∈ U, (c : ℝ) ≤ |(fderiv ℝ Ψ x).det|) {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : AEStronglyMeasurable f (μ.restrict V)) :
    AEStronglyMeasurable (fun x => f (Ψ x)) (μ.restrict U) := by
  have hae : AEMeasurable Ψ (μ.restrict U) :=
    h.continuousOn.aemeasurable h.isOpen_source.measurableSet
  have hle := h.map_restrict_le (μ := μ) hc hdet
  exact (hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)).comp_aemeasurable hae

/-- **Composition with `Ψ` in `L^p`.** If `|det DΨ| ≥ c > 0` on `U`, then
`‖f ∘ Ψ‖_{L^p(U)} ≤ c^{-1/p} ‖f‖_{L^p(V)}` for every `p`, `f` strongly measurable
on `V`. -/
theorem eLpNorm_comp_le (h : C1DiffeoOn Ψ U V) {c : ℝ≥0} (hc : 0 < c)
    (hdet : ∀ x ∈ U, (c : ℝ) ≤ |(fderiv ℝ Ψ x).det|) {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : AEStronglyMeasurable f (μ.restrict V)) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (Ψ x)) p (μ.restrict U) ≤
      (c : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * eLpNorm f p (μ.restrict V) := by
  have hae : AEMeasurable Ψ (μ.restrict U) :=
    h.continuousOn.aemeasurable h.isOpen_source.measurableSet
  have hle := h.map_restrict_le (μ := μ) hc hdet
  have hc0 : (c : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
  have hfm : AEStronglyMeasurable f ((μ.restrict U).map Ψ) :=
    hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  have e := eLpNorm_map_measure (p := p) hfm hae
  calc eLpNorm (fun x => f (Ψ x)) p (μ.restrict U) = eLpNorm f p ((μ.restrict U).map Ψ) := e.symm
    _ ≤ eLpNorm f p ((c : ℝ≥0∞)⁻¹ • μ.restrict V) := eLpNorm_mono_measure _ hle
    _ = _ := by rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]

end C1DiffeoOn

/-- **`W^{1,p}` pulls back under `C¹` diffeomorphisms with bounded distortion.** If
`‖DΨ‖ ≤ M` and `|det DΨ| ≥ c > 0` on `U`, `1 ≤ p ≤ ∞`, and `(u, g) ∈ W^{1,p}(V)`, then
`(u ∘ Ψ, (g ∘ Ψ) DΨ) ∈ W^{1,p}(U)`, with
`‖u ∘ Ψ‖_{L^p(U)} ≤ c^{-1/p} ‖u‖_{L^p(V)}` and
`‖(g ∘ Ψ) DΨ‖_{L^p(U)} ≤ M c^{-1/p} ‖g‖_{L^p(V)}`. -/
theorem MemW1pOn.comp_c1Diffeo (h : C1DiffeoOn Ψ U V) {p : ℝ≥0∞} {M c : ℝ≥0} (hc : 0 < c)
    (hM : ∀ x ∈ U, ‖fderiv ℝ Ψ x‖ ≤ M) (hdet : ∀ x ∈ U, (c : ℝ) ≤ |(fderiv ℝ Ψ x).det|)
    (hu : MemW1pOn μ V p u g) :
    MemW1pOn μ U p (fun x => u (Ψ x)) (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) ∧
    eLpNorm (fun x => u (Ψ x)) p (μ.restrict U) ≤
      (c : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * eLpNorm u p (μ.restrict V) ∧
    eLpNorm (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) ≤
      M * ((c : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * eLpNorm g p (μ.restrict V)) := by
  have hu1 := h.eLpNorm_comp_le hc hdet hu.1.aestronglyMeasurable p
  have hg1 := h.eLpNorm_comp_le hc hdet hu.2.1.aestronglyMeasurable p
  have hgm : AEStronglyMeasurable (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) (μ.restrict U) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).aestronglyMeasurable_comp₂
      (h.aestronglyMeasurable_comp hc hdet hu.2.1.aestronglyMeasurable)
      (h.continuousOn_fderiv.aestronglyMeasurable h.isOpen_source.measurableSet)
  have hb : eLpNorm (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) ≤
      M * eLpNorm (fun x => g (Ψ x)) p (μ.restrict U) := by
    have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgm (c := (M : ℝ)) (g := fun x => g (Ψ x))
      ((ae_restrict_iff' h.isOpen_source.measurableSet).2 (ae_of_all _ fun x hx => by
        calc ‖(g (Ψ x)).comp (fderiv ℝ Ψ x)‖ ≤ ‖g (Ψ x)‖ * ‖fderiv ℝ Ψ x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M * ‖g (Ψ x)‖ := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))) p
    rwa [ENNReal.ofReal_coe_nnreal] at this
  have hw := HasWeakDerivOn.comp_c1Diffeo h hu.2.2
  have hg2 : eLpNorm (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) ≤
      M * ((c : ℝ≥0∞)⁻¹ ^ (1 / p).toReal * eLpNorm g p (μ.restrict V)) :=
    hb.trans (mul_le_mul' le_rfl hg1)
  have hlt : (c : ℝ≥0∞)⁻¹ ^ (1 / p).toReal ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ?_
    exact ENNReal.inv_ne_top.2 (by exact_mod_cast hc.ne')
  have l1 : eLpNorm (fun x => u (Ψ x)) p (μ.restrict U) < ⊤ :=
    lt_of_le_of_lt hu1 (ENNReal.mul_lt_top hlt.lt_top hu.1.eLpNorm_lt_top)
  have l2 : eLpNorm (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) < ⊤ :=
    lt_of_le_of_lt hg2 (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top hlt.lt_top hu.2.1.eLpNorm_lt_top))
  have m1 : MemLp (fun x => u (Ψ x)) p (μ.restrict U) := l1
  have m2 : MemLp (fun x => (g (Ψ x)).comp (fderiv ℝ Ψ x)) p (μ.restrict U) := l2
  exact ⟨⟨m1, m2, hw⟩, hu1, hg2⟩

end

end AnalysisBase.Sobolev.OpenWeak
