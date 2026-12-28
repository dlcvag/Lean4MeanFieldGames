/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DomBVTimeMarginal
import AnalysisBase.BoundedVariation.DomBVTimeGreen

/-!
# The BV class on a sub-cylinder `(s,t) × Ω`: time Green identity with slice traces

For `u` with `HasDomBV Ω μ T u g τ u0 uEnd uLat`, a `C¹` test `χ` of the space variable, and almost
every `s < t` in `(0,T)`,
`∫_Ω u(t,x) χ(x) dx - ∫_Ω u(s,x) χ(x) dx = ∫_{(s,t] × Ω} χ dτ`
(`HasDomBV.moment_sub_ae`), that is, `t ↦ ∫ u(t) χ` is a function of bounded variation of time
with derivative the time marginal of `χ τ`. This is the first-order content of the restriction of
`u` to a sub-cylinder `(s,t) × Ω`, whose time traces are the slices `u(s,·)` and `u(t,·)`. It
follows from the initial moment identity of `DomBVTimeMarginal` at `s` and `t`, with no further
Lebesgue-point argument.

* `HasDomBV.green_time_subcylinder`: **the time Green identity on the sub-cylinder `(s,t] × Ω`**,
  for almost every pair `s < t` and every `C¹` function `φ` of `(r, x)`,
  `∫∫_{s < r ≤ t} u ∂ᵣφ = -∫_{(s,t]×Ω} φ dτ + ∫_Ω u(t,·) φ(t,·) - ∫_Ω u(s,·) φ(s,·)`.
  That is, the restriction of `u` to the sub-cylinder satisfies the time identity of `HasDomBV`
  with initial trace `u(s,·)` and terminal trace `u(t,·)`: the slices are the new time traces. It
  follows from `moment_initial_T_all_ae` (the initial identity at the intermediate times `s`,
  `t`, with time-dependent test) by subtraction.

The box has no counterpart statement (`HasBoxBV` has no restriction
lemma): the periodic-cylinder library has the analogue `CylinderBVInteriorTraces`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

namespace HasDomBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Set E} {μ : Measure E}
  [μ.IsAddHaarMeasure] {T : ℝ} {δ : ℝ} {U : Set E} {u : ℝ × E → ℝ}
  {g : ℝ × E → E →L[ℝ] ℝ} {τ : SignedMeasure (ℝ × E)} {u0 uEnd : E → ℝ}
  {uLat : ℝ × E → ℝ} {χ : E → ℝ}

/-- **Differences of moments are the time marginal of `τ`.** For `χ` of class `C¹` and almost
every pair `s < t` in `(0,T)`,
`∫_Ω u(t,·) χ - ∫_Ω u(s,·) χ = ∫_{(s,t] × Ω} χ dτ`. -/
theorem moment_sub_ae (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) (hχ : ContDiff ℝ 1 χ) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      s < t → domBVMoment μ Ω u χ t - domBVMoment μ Ω u χ s =
        ∫ᵛ z in Prod.fst ⁻¹' Ioc s t, χ z.2 ∂•τ := by
  have H := h.moment_initial_ae hC hbdd hχ
  have hint : τ.Integrable (fun z : ℝ × E => χ z.2) :=
    h.integrable_test hC hbdd (hχ.continuous.comp continuous_snd)
  filter_upwards [H] with s hs
  filter_upwards [H] with t ht hst
  have hsplit : (Prod.fst ⁻¹' Iic t : Set (ℝ × E)) =
      Prod.fst ⁻¹' Iic s ∪ Prod.fst ⁻¹' Ioc s t := by
    ext z
    simp only [mem_preimage, mem_union, mem_Iic, mem_Ioc]
    constructor
    · intro hz
      by_cases h1 : z.1 ≤ s
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.1 h1, hz⟩
    · rintro (h1 | h1)
      · exact h1.trans hst.le
      · exact h1.2
  have hdisj : Disjoint (Prod.fst ⁻¹' Iic s : Set (ℝ × E)) (Prod.fst ⁻¹' Ioc s t) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact absurd h1 (not_le.2 h2.1)
  have hms : MeasurableSet (Prod.fst ⁻¹' Iic s : Set (ℝ × E)) :=
    measurable_fst measurableSet_Iic
  have hmst : MeasurableSet (Prod.fst ⁻¹' Ioc s t : Set (ℝ × E)) :=
    measurable_fst measurableSet_Ioc
  have hU := VectorMeasure.setIntegral_union (B := ContinuousLinearMap.lsmul ℝ ℝ) hdisj hms hmst
    hint.integrableOn hint.integrableOn
  rw [← hsplit] at hU
  rw [ht, hs, hU]
  ring

/-- **The time Green identity on a sub-cylinder; the slices are the new time traces.** For almost
every `s < t` in `(0,T)` and every `C¹` function `φ` of `(r, x)`,
`∫∫_{s < r ≤ t} u ∂ᵣφ = -∫_{(s,t]×Ω} φ dτ + ∫_Ω u(t,·) φ(t,·) - ∫_Ω u(s,·) φ(s,·)`.
The slice `u(s,·)` plays the role of `u0` and `u(t,·)` that of `uEnd` for the restriction of `u`
to `(s,t) × Ω`. (The interval is `(s,t]` in the time measure and in the bulk integral; the two
differ from `(s,t)` by the time slice `{t} × Ω`, which carries mass of `τ` for at most countably
many `t`.) -/
theorem green_time_subcylinder (hC : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω)
    (h : HasDomBV Ω μ T u g τ u0 uEnd uLat) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) T)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      s < t → ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ →
        ∫ z in Prod.fst ⁻¹' Ioc s t, u z * fderiv ℝ φ z (1, 0) ∂domCylinderMeasure Ω μ T =
          -(∫ᵛ z in Prod.fst ⁻¹' Ioc s t, φ z ∂•τ) +
            (∫ x in Ω, u (t, x) * φ (t, x) ∂μ) - ∫ x in Ω, u (s, x) * φ (s, x) ∂μ := by
  have H := h.moment_initial_T_all_ae hC hbdd
  filter_upwards [H] with s hs
  filter_upwards [H] with t ht hst φ hφ
  have hsplit : (Prod.fst ⁻¹' Iic t : Set (ℝ × E)) =
      Prod.fst ⁻¹' Iic s ∪ Prod.fst ⁻¹' Ioc s t := by
    ext z
    simp only [mem_preimage, mem_union, mem_Iic, mem_Ioc]
    constructor
    · intro hz
      by_cases h1 : z.1 ≤ s
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.1 h1, hz⟩
    · rintro (h1 | h1)
      · exact h1.trans hst.le
      · exact h1.2
  have hdisj : Disjoint (Prod.fst ⁻¹' Iic s : Set (ℝ × E)) (Prod.fst ⁻¹' Ioc s t) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact absurd h1 (not_le.2 h2.1)
  have hms : MeasurableSet (Prod.fst ⁻¹' Iic s : Set (ℝ × E)) := measurable_fst measurableSet_Iic
  have hmst : MeasurableSet (Prod.fst ⁻¹' Ioc s t : Set (ℝ × E)) :=
    measurable_fst measurableSet_Ioc
  have hint : τ.Integrable (fun z : ℝ × E => φ z) := h.integrable_test hC hbdd hφ.continuous
  have hU := VectorMeasure.setIntegral_union (B := ContinuousLinearMap.lsmul ℝ ℝ) hdisj hms hmst
    hint.integrableOn hint.integrableOn
  rw [← hsplit] at hU
  have hb : Integrable (fun z => u z * fderiv ℝ φ z (1, 0)) (domCylinderMeasure Ω μ T) :=
    domBV_integrable_mul_continuous hC hbdd h.integrable_u
      ((hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1 : ℝ), (0 : E)))))
  have hB := setIntegral_union hdisj hmst hb.integrableOn hb.integrableOn
  rw [← hsplit] at hB
  have e1 := ht φ hφ
  have e2 := hs φ hφ
  simp only [domBVMomentT] at e1 e2
  rw [hU, hB] at e1
  linarith

end HasDomBV

end

end AnalysisBase.BoundedVariation
