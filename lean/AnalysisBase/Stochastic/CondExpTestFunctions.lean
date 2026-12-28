/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # Conditional expectations from bounded continuous test functions

Groundwork for Øksendal, *Stochastic Differential Equations*, Chapter 7. The Markov property states
`E[G(Φ) | 𝒜] = ∫ G dQ_ξ` for every bounded Borel function `G`, where `ξ` is `𝒜`-measurable and `Q_y`
is the law of the process that starts at `y`. For bounded continuous `G` it comes from continuity
in the initial value. This file passes from bounded continuous to bounded Borel `G`.

Measurability in `y`: the integral of a closed set's outer approximations tends to its measure, and
the closed sets are a π-system that generates the Borel σ-algebra, so `y ↦ Q_y` is a kernel. The
identity: for `C ∈ 𝒜`, the image of `P` restricted to `C` under `Φ` and the mixture
`∫_C Q_{ξ(ω)} P(dω)` are finite Borel measures with the same integrals of bounded continuous
functions, so they are equal.

## Main results

* `AnalysisBase.Stochastic.measurable_measure_of_forall_integral_boundedContinuous`: a family of
  probability measures is measurable if its integrals of bounded continuous functions are.
* `AnalysisBase.Stochastic.measurable_integral_of_forall_boundedContinuous`: then so are its
  integrals of Borel functions.
* `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_forall_boundedContinuous`:
  `E[G(Φ) | 𝒜] = ∫ G dQ_ξ` for bounded Borel `G` if `∫_C F(Φ) dP = ∫_C (∫ F dQ_ξ) dP` for `C ∈ 𝒜`
  and bounded continuous `F`. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal BoundedContinuousFunction

namespace AnalysisBase.Stochastic

variable {S H : Type*} [MeasurableSpace S] [TopologicalSpace H] [HasOuterApproxClosed H]
  [MeasurableSpace H] [BorelSpace H] {Q : S → Measure H} [∀ y, IsProbabilityMeasure (Q y)]

/-- **Measurability from bounded continuous functions**: a family of Borel probability measures
`Q_y` is measurable in `y` if `y ↦ ∫ F dQ_y` is measurable for every bounded continuous `F`. -/
theorem measurable_measure_of_forall_integral_boundedContinuous
    (hQ : ∀ F : H →ᵇ ℝ, Measurable fun y ↦ ∫ x, F x ∂(Q y)) : Measurable Q := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set H | IsClosed s}) ?_ isPiSystem_isClosed fun s hs ↦ ?_
  · rw [BorelSpace.measurable_eq (α := H), borel_eq_generateFrom_isClosed]
  -- `Q_y(s)` is the limit of the integrals of the outer approximations of the closed set `s`
  refine measurable_of_tendsto_metrizable (f := fun N y ↦ ∫⁻ x, hs.apprSeq N x ∂(Q y))
    (fun N ↦ ?_) (tendsto_pi_nhds.2 fun y ↦ HasOuterApproxClosed.tendsto_lintegral_apprSeq hs (Q y))
  have h : ∀ y, ∫⁻ x, hs.apprSeq N x ∂(Q y) =
      ENNReal.ofReal (∫ x, ((hs.apprSeq N x : ℝ≥0) : ℝ) ∂(Q y)) := fun y ↦ by
    rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
      ENNReal.ofReal_toReal
        (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (Q y) (hs.apprSeq N)).ne]
  simp only [h]
  exact (hQ ⟨⟨fun x ↦ (hs.apprSeq N x : ℝ), NNReal.continuous_coe.comp (hs.apprSeq N).continuous⟩,
    (hs.apprSeq N).map_bounded'⟩).ennreal_ofReal

/-- **Integrals of Borel functions depend measurably on the parameter** if the integrals of bounded
continuous functions do. -/
theorem measurable_integral_of_forall_boundedContinuous
    (hQ : ∀ F : H →ᵇ ℝ, Measurable fun y ↦ ∫ x, F x ∂(Q y)) {G : H → ℝ} (hG : Measurable G) :
    Measurable fun y ↦ ∫ x, G x ∂(Q y) := by
  let κ : Kernel S H := ⟨Q, measurable_measure_of_forall_integral_boundedContinuous hQ⟩
  exact (StronglyMeasurable.integral_kernel (κ := κ) hG.stronglyMeasurable).measurable

/-- **From bounded continuous to bounded Borel functions in a conditional expectation**: let `ξ` be
`𝒜`-measurable and `Q_y` probability measures. If `y ↦ ∫ F dQ_y` is measurable and
`∫_C F(Φ) dP = ∫_C (∫ F dQ_{ξ(ω)}) P(dω)` for every bounded continuous `F` and `C ∈ 𝒜`, then
`E[G(Φ) | 𝒜] = ∫ G dQ_ξ` almost surely for every bounded Borel `G`. -/
theorem condExp_comp_ae_eq_of_forall_boundedContinuous {Ω : Type*} {𝒜 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (h𝒜 : 𝒜 ≤ mΩ) {ξ : Ω → S} (hξ : Measurable[𝒜] ξ)
    {Φ : Ω → H} (hΦ : Measurable Φ) (hQ : ∀ F : H →ᵇ ℝ, Measurable fun y ↦ ∫ x, F x ∂(Q y))
    (hPQ : ∀ F : H →ᵇ ℝ, ∀ C, MeasurableSet[𝒜] C →
      ∫ ω in C, F (Φ ω) ∂P = ∫ ω in C, ∫ x, F x ∂(Q (ξ ω)) ∂P)
    {G : H → ℝ} (hG : Measurable G) (hGb : ∃ M, ∀ x, |G x| ≤ M) :
    P[fun ω ↦ G (Φ ω) | 𝒜] =ᵐ[P] fun ω ↦ ∫ x, G x ∂(Q (ξ ω)) := by
  obtain ⟨M, hM⟩ := hGb
  have hξm : Measurable ξ := hξ.mono h𝒜 le_rfl
  let κ : Kernel Ω H :=
    ⟨fun ω ↦ Q (ξ ω), (measurable_measure_of_forall_integral_boundedContinuous hQ).comp hξm⟩
  have : IsMarkovKernel κ := ⟨fun ω ↦ inferInstanceAs (IsProbabilityMeasure (Q (ξ ω)))⟩
  -- the integral of a bounded function against the mixture of the `Q_ξ` over `C`
  have hmix : ∀ (C : Set Ω) {f : H → ℝ}, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      ∫ x, f x ∂(κ ∘ₘ P.restrict C) = ∫ ω in C, ∫ x, f x ∂(Q (ξ ω)) ∂P := by
    rintro C f hf ⟨M, hM⟩
    rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
      hf.aestronglyMeasurable, Measure.integral_compProd]
    · rfl
    · exact Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
        (.of_forall fun p ↦ hM p.2)
  -- the two finite measures agree on bounded continuous functions, so they are equal
  have hmeas : ∀ C, MeasurableSet[𝒜] C → (P.restrict C).map Φ = κ ∘ₘ P.restrict C := fun C hC ↦ by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
    rw [integral_map hΦ.aemeasurable F.continuous.measurable.aestronglyMeasurable, hPQ F C hC,
      hmix C F.continuous.measurable ⟨‖F‖, fun x ↦ F.norm_coe_le_norm x⟩]
  have hint : Integrable (fun ω ↦ G (Φ ω)) P :=
    Integrable.of_bound (hG.comp hΦ).aestronglyMeasurable M (.of_forall fun ω ↦ hM (Φ ω))
  have hgm : Measurable[𝒜] fun ω ↦ ∫ x, G x ∂(Q (ξ ω)) :=
    (measurable_integral_of_forall_boundedContinuous hQ hG).comp hξ
  have hgb : ∀ ω, ‖∫ x, G x ∂(Q (ξ ω))‖ ≤ M := fun ω ↦ by
    have h : ‖∫ x, G x ∂(Q (ξ ω))‖ ≤ M * (Q (ξ ω)).real Set.univ :=
      norm_integral_le_of_norm_le_const (.of_forall hM)
    simpa using h
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒜 hint (fun C _ _ ↦ ?_) (fun C hC _ ↦ ?_)
    hgm.stronglyMeasurable.aestronglyMeasurable).symm
  · exact (Integrable.of_bound (hgm.mono h𝒜 le_rfl).aestronglyMeasurable M
      (.of_forall hgb)).integrableOn
  · rw [← hmix C hG ⟨M, hM⟩, ← hmeas C hC,
      integral_map hΦ.aemeasurable hG.aestronglyMeasurable]

end AnalysisBase.Stochastic
