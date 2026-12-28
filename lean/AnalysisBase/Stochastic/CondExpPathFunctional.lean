/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # Conditional expectations of functionals of a whole path

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 7.2. The strong Markov
property is first proved for functions of the process at finitely many times, (7.2.4), and then
extended to every bounded `M_∞`-measurable random variable, (7.2.5). Such a variable is `G(Φ)`, with
`Φ : Ω → (ι → E)` the path and `G` a bounded function on the paths, measurable for the product
σ-algebra. The index set `ι` is uncountable in the application, so the product is neither Polish nor
metrizable, and the passage has to go through the cylinder sets.

The cylinder sets, given by finitely many coordinates and a measurable set of their values, are a
π-system that generates the product σ-algebra. Measurability in `y`: `y ↦ Q_y(C)` is measurable for
every cylinder `C`, hence for every measurable set, so `y ↦ Q_y` is a kernel. The identity: for
`C₀ ∈ 𝒜`, the image of `P` restricted to `C₀` under `Φ` and the mixture `∫_{C₀} Q_{ξ(ω)} P(dω)` are
finite measures with the same value on every cylinder, and the whole space is a cylinder, so they
are equal. Integrating `G` against both gives `∫_{C₀} G(Φ) dP = ∫_{C₀} (∫ G dQ_ξ) dP`. Since
`∫ G dQ_ξ` is `𝒜`-measurable, it is the conditional expectation.

## Main results

* `AnalysisBase.Stochastic.measurable_measure_of_forall_finset_restrict`: a family of probability
  measures on a product is measurable in the parameter if it is on the cylinder sets.
* `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_forall_finset_restrict`: the identity
  `E[G(Φ) | 𝒜] = ∫ G dQ_ξ` for bounded functions of finitely many coordinates gives it for bounded
  measurable functions of all of them. -/

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {S ι E : Type*} [MeasurableSpace S] [MeasurableSpace E] {Q : S → Measure (ι → E)}
  [∀ y, IsProbabilityMeasure (Q y)]

/-- **Measurability from the cylinder sets**: a family `Q_y` of probability measures on a product is
measurable in `y` if `y ↦ Q_y(C)` is measurable for every cylinder `C`, the set of the `x` whose
coordinates in a finite set `I` are in a measurable `A`. -/
theorem measurable_measure_of_forall_finset_restrict
    (hQ : ∀ (I : Finset ι) (A : Set (I → E)), MeasurableSet A →
      Measurable fun y ↦ Q y (I.restrict ⁻¹' A)) : Measurable Q := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := measurableCylinders fun _ : ι ↦ E) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders fun s hs ↦ ?_
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders s).1 hs
  exact hQ I A hA

/-- **From finitely many coordinates to the whole path in a conditional expectation**: let `ξ` be
`𝒜`-measurable and `Q_y` probability measures on the product, with `y ↦ Q_y(C)` measurable for every
cylinder `C`. If `P(C₀ ∩ {Φ ∈ C}) = ∫_{C₀} Q_{ξ(ω)}(C) P(dω)` for every cylinder `C` and
`C₀ ∈ 𝒜`, then `E[G(Φ) | 𝒜] = ∫ G dQ_ξ` almost surely for every bounded measurable `G`. -/
theorem condExp_comp_ae_eq_of_forall_finset_restrict {Ω : Type*} {𝒜 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (h𝒜 : 𝒜 ≤ mΩ) {ξ : Ω → S} (hξ : Measurable[𝒜] ξ)
    {Φ : Ω → ι → E} (hΦ : Measurable Φ)
    (hQ : ∀ (I : Finset ι) (A : Set (I → E)), MeasurableSet A →
      Measurable fun y ↦ Q y (I.restrict ⁻¹' A))
    (hPQ : ∀ (I : Finset ι) (A : Set (I → E)), MeasurableSet A → ∀ C, MeasurableSet[𝒜] C →
      P (C ∩ Φ ⁻¹' (I.restrict ⁻¹' A)) = ∫⁻ ω in C, Q (ξ ω) (I.restrict ⁻¹' A) ∂P)
    {G : (ι → E) → ℝ} (hG : Measurable G) (hGb : ∃ M, ∀ x, |G x| ≤ M) :
    P[fun ω ↦ G (Φ ω) | 𝒜] =ᵐ[P] fun ω ↦ ∫ x, G x ∂(Q (ξ ω)) := by
  obtain ⟨M, hM⟩ := hGb
  have hQm : Measurable Q := measurable_measure_of_forall_finset_restrict hQ
  let κ : Kernel Ω (ι → E) := ⟨fun ω ↦ Q (ξ ω), hQm.comp (hξ.mono h𝒜 le_rfl)⟩
  have : IsMarkovKernel κ := ⟨fun ω ↦ inferInstanceAs (IsProbabilityMeasure (Q (ξ ω)))⟩
  -- the integral of `G` against the mixture of the `Q_ξ` over `C`
  have hmix : ∀ C : Set Ω,
      ∫ x, G x ∂(κ ∘ₘ P.restrict C) = ∫ ω in C, ∫ x, G x ∂(Q (ξ ω)) ∂P := fun C ↦ by
    rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
      hG.aestronglyMeasurable, Measure.integral_compProd]
    · rfl
    · exact Integrable.of_bound (hG.comp measurable_snd).aestronglyMeasurable M
        (.of_forall fun p ↦ hM p.2)
  -- the two finite measures agree on the cylinders, so they are equal
  have hmeas : ∀ C, MeasurableSet[𝒜] C → (P.restrict C).map Φ = κ ∘ₘ P.restrict C := fun C hC ↦ by
    have hcyl : ∀ s ∈ measurableCylinders fun _ : ι ↦ E,
        (P.restrict C).map Φ s = (κ ∘ₘ P.restrict C) s := fun s hs ↦ by
      obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders s).1 hs
      rw [Measure.map_apply hΦ hA.cylinder, Measure.restrict_apply (hΦ hA.cylinder),
        Measure.bind_apply hA.cylinder κ.measurable.aemeasurable, Set.inter_comm]
      exact hPQ I A hA C hC
    exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders hcyl (hcyl _ (univ_mem_measurableCylinders _))
  have hint : Integrable (fun ω ↦ G (Φ ω)) P :=
    Integrable.of_bound (hG.comp hΦ).aestronglyMeasurable M (.of_forall fun ω ↦ hM (Φ ω))
  have hgm : Measurable[𝒜] fun ω ↦ ∫ x, G x ∂(Q (ξ ω)) :=
    (StronglyMeasurable.integral_kernel (κ := (⟨Q, hQm⟩ : Kernel S (ι → E)))
      hG.stronglyMeasurable).measurable.comp hξ
  have hgb : ∀ ω, ‖∫ x, G x ∂(Q (ξ ω))‖ ≤ M := fun ω ↦ by
    have h : ‖∫ x, G x ∂(Q (ξ ω))‖ ≤ M * (Q (ξ ω)).real Set.univ :=
      norm_integral_le_of_norm_le_const (.of_forall hM)
    simpa using h
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒜 hint (fun C _ _ ↦ ?_) (fun C hC _ ↦ ?_)
    hgm.stronglyMeasurable.aestronglyMeasurable).symm
  · exact (Integrable.of_bound (hgm.mono h𝒜 le_rfl).aestronglyMeasurable M
      (.of_forall hgb)).integrableOn
  · rw [← hmix C, ← hmeas C hC, integral_map hΦ.aemeasurable hG.aestronglyMeasurable]

end AnalysisBase.Stochastic
