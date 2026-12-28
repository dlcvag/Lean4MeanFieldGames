/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexRellich
import AnalysisBase.TimeSpaces.SimonConvexCore

/-!
# The extension operator of a bounded convex `C²` domain as `ExtData`

The Sobolev extension operator `extOp Ω χ` of `Sobolev/ConvexExtension` (glue `u` to `u ∘ R`
across the boundary and cut off with `χ`) has all the properties required of an
`ExtData`: it is additive, bounded in `L¹` (`eLpNorm_extBar_le`), supported in a fixed ball, the
identity on `Ω`, jointly measurable, and satisfies the `W^{1,1}` translation estimate
(`eLpNorm_translate_sub_le`).

* `memW1pOn_of_contDiff`: a `C¹` function on `E` lies in `W^{1,p}(Ω)` for bounded open `Ω`.
* `nonempty_extData`: **the extension data of a bounded convex `C²` domain.**
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal ContDiff

namespace AnalysisBase.TimeSpaces

open AnalysisBase.Sobolev.OpenWeak AnalysisBase.Domains

noncomputable section

set_option linter.unusedSectionVars false

section Ext

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- A continuous function lies in `L^p(Ω)` for a bounded `Ω`. -/
theorem memLp_restrict_of_continuous (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {β : Type*} [NormedAddCommGroup β] {f : E → β} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (μ.restrict Ω) := by
  have : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hΩ fun x hx => hC x (subset_closure hx))

/-- **A `C¹` function lies in `W^{1,p}(Ω)`** (bounded open `Ω`), with its derivative as weak
derivative. -/
theorem memW1pOn_of_contDiff (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {w : E → ℝ}
    (hw : ContDiff ℝ 1 w) (p : ℝ≥0∞) : MemW1pOn μ Ω p w (fun x => fderiv ℝ w x) :=
  ⟨memLp_restrict_of_continuous hΩ.measurableSet hb hw.continuous p,
    memLp_restrict_of_continuous hΩ.measurableSet hb (hw.continuous_fderiv (by simp)) p,
    hasWeakDerivOn_of_contDiffOn hΩ hw.contDiffOn⟩

/-- The reflection across the boundary is measurable. -/
theorem measurable_collarReflection (Ω : Set E) : Measurable (collarReflection Ω) := by
  unfold collarReflection
  have h1 : Measurable (signedDist Ω) := (signedDist_lipschitz Ω).continuous.measurable
  have h2 : Measurable (gradient (signedDist Ω)) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (signedDist Ω))
  exact measurable_id.sub ((h1.const_mul 2).smul h2)

/-- **Joint measurability of the extension of a measurable family.** -/
theorem measurable_extOp_joint (hΩ : MeasurableSet Ω) {χ : E → ℝ} (hχ : Measurable χ)
    {u : ℝ × E → ℝ} (hu : Measurable u) :
    Measurable fun z : ℝ × E => extOp Ω χ (fun y => u (z.1, y)) z.2 := by
  unfold extOp extBar
  refine (hχ.comp measurable_snd).mul ?_
  refine Measurable.ite (measurableSet_preimage measurable_snd hΩ) hu ?_
  exact hu.comp (measurable_fst.prodMk ((measurable_collarReflection Ω).comp measurable_snd))

/-- **The extension data of a bounded convex `C²` domain.** -/
theorem nonempty_extData (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) : Nonempty (ExtData μ Ω) := by
  obtain ⟨M, hM⟩ := h.exists_hessian_bound
  obtain ⟨χ, hχ, hχc, hχs, hχ1, hext⟩ :=
    exists_sobolevExtension (μ := μ) h hconv hb h.delta_pos le_rfl hM
  obtain ⟨Cx, hCx, hX⟩ := hext (p := 1) le_rfl ENNReal.one_ne_top
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨C₁, hC₁⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hΩ : MeasurableSet Ω := h.isOpen_domain.measurableSet
  have hχm : Measurable χ := hχ.continuous.measurable
  set D : Set E := {x | -δ < signedDist Ω x} with hD
  have hDm : MeasurableSet D :=
    (isOpen_lt continuous_const (signedDist_lipschitz Ω).continuous).measurableSet
  have hmeasExt : ∀ {w : E → ℝ}, Continuous w → Measurable (extOp Ω χ w) := by
    intro w hw
    have := measurable_extOp_joint hΩ hχm (u := fun z : ℝ × E => w z.2) (hw.measurable.comp
      measurable_snd)
    exact this.comp (measurable_prodMk_left (x := (0 : ℝ)))
  refine ⟨⟨extOp Ω χ, R, ENNReal.ofReal C₁ * extConstU δ M (Module.finrank ℝ E) 1, Cx, ?_,
    hCx.ne, ?_, ?_, ?_, ?_, fun u hu => measurable_extOp_joint hΩ hχm hu.measurable, ?_⟩⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (extConstU_lt_top _ _ _ _).ne
  · intro w₁ w₂
    funext x
    simp [extOp, extBar_sub, mul_sub]
  · intro w hw
    obtain ⟨hmeas, hbd⟩ := eLpNorm_extBar_le (μ := μ) h hconv h.delta_pos le_rfl hM (p := 1)
      le_rfl hw.aestronglyMeasurable
    have hsupp : (fun x => ‖extOp Ω χ w x‖ₑ).support ⊆ D := by
      intro x hx
      by_contra hxD
      have : x ∉ tsupport χ := fun hxt => hxD (hχs hxt)
      apply hx
      simp [extOp, image_eq_zero_of_notMem_tsupport this]
    calc ∫⁻ x, ‖extOp Ω χ w x‖ₑ ∂μ = ∫⁻ x in D, ‖extOp Ω χ w x‖ₑ ∂μ :=
          (setLIntegral_eq_of_support_subset hsupp).symm
      _ ≤ ∫⁻ x in D, ENNReal.ofReal C₁ * ‖extBar Ω w x‖ₑ ∂μ := by
          refine lintegral_mono fun x => ?_
          simp only [extOp, enorm_mul]
          refine mul_le_mul' ?_ le_rfl
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC₁ x)
      _ = ENNReal.ofReal C₁ * eLpNorm (extBar Ω w) 1 (μ.restrict D) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_enorm hmeas]
      _ ≤ ENNReal.ofReal C₁ * (extConstU δ M (Module.finrank ℝ E) 1 *
            eLpNorm w 1 (μ.restrict Ω)) := mul_le_mul' le_rfl hbd
      _ = (ENNReal.ofReal C₁ * extConstU δ M (Module.finrank ℝ E) 1) *
            ∫⁻ x in Ω, ‖w x‖ₑ ∂μ := by
          rw [eLpNorm_one_eq_lintegral_enorm hw.aestronglyMeasurable, mul_assoc]
  · intro w x hx
    by_contra hne
    have hxt : x ∈ tsupport χ := by
      by_contra hxt
      exact hne (by simp [extOp, image_eq_zero_of_notMem_tsupport hxt])
    have := hR hxt
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hx)
  · intro w x hx
    rw [extOp, extBar_of_mem hx, hχ1 x (subset_closure hx), one_mul]
  · intro w hw v
    have hW := memW1pOn_of_contDiff (μ := μ) h.isOpen_domain hb hw 1
    obtain ⟨hW', -, -, -, hbd⟩ := hX hW
    have h1 := eLpNorm_translate_sub_le (μ := μ) le_rfl ENNReal.one_ne_top hW' v
    have hm : Measurable fun x => extOp Ω χ w (x + v) - extOp Ω χ w x :=
      ((hmeasExt hw.continuous).comp (measurable_id.add_const v)).sub (hmeasExt hw.continuous)
    rw [← eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable]
    refine h1.trans (mul_le_mul' le_rfl ?_)
    calc eLpNorm (extOpG Ω χ w fun x => fderiv ℝ w x) 1 μ
        ≤ eLpNorm (extOp Ω χ w) 1 μ + eLpNorm (extOpG Ω χ w fun x => fderiv ℝ w x) 1 μ :=
          le_add_self
      _ ≤ Cx * (eLpNorm w 1 (μ.restrict Ω) +
            eLpNorm (fun x => fderiv ℝ w x) 1 (μ.restrict Ω)) := hbd
      _ = Cx * (∫⁻ x in Ω, ‖w x‖ₑ ∂μ + ∫⁻ x in Ω, ‖fderiv ℝ w x‖ₑ ∂μ) := by
          rw [eLpNorm_one_eq_lintegral_enorm hw.continuous.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_enorm
              (hw.continuous_fderiv (by simp)).aestronglyMeasurable]

end Ext

end

end AnalysisBase.TimeSpaces
