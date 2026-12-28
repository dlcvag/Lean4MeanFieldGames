/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: measurable versions of Carathéodory functions

A Carathéodory function, with almost-everywhere measurable sections and almost-everywhere
continuous in its second variable, has a jointly measurable version off one null set; and a
function measurable for a product measure has almost-everywhere measurable sections where it is
continuous in its second variable.
-/

open MeasureTheory Filter Set Topology TopologicalSpace

namespace AnalysisBase.Lp

variable {X S β : Type*} [MeasurableSpace X]
  [TopologicalSpace β] [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]

/-- **Measurable version of a Carathéodory function.** Let `S` be a separable metrizable space
and `f : X → S → β`. If every section `x ↦ f x s` is `μ`-almost-everywhere measurable and `f x`
is continuous for `μ`-almost every `x`, there is a jointly measurable `g` with `g x = f x`, as
functions on `S`, for `μ`-almost every `x`. -/
theorem exists_measurable_ae_eq_of_caratheodory
    [TopologicalSpace S] [MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Zero β]
    {μ : Measure X} {f : X → S → β}
    (hmeas : ∀ s, AEMeasurable (fun x => f x s) μ)
    (hcont : ∀ᵐ x ∂μ, Continuous (f x)) :
    ∃ g : X → S → β, Measurable (Function.uncurry g) ∧ ∀ᵐ x ∂μ, g x = f x := by
  sorry

/-- **Sections of a function measurable for a product measure.** Let `f : X → S → β` be
almost-everywhere measurable for `μ.prod ν`, and continuous on `K ⊆ S` in its second variable for
`μ`-almost every `x`. If `ν` charges `U ∩ K` for every neighbourhood `U` of a point `s ∈ K`, then
`x ↦ f x s` is `μ`-almost-everywhere measurable. -/
theorem aemeasurable_section_of_aemeasurable_prod
    [TopologicalSpace S] [FrechetUrysohnSpace S] [MeasurableSpace S]
    {μ : Measure X} {ν : Measure S} [SFinite μ] [SFinite ν] {K : Set S} {f : X → S → β}
    (hf : AEMeasurable (Function.uncurry f) (μ.prod ν))
    (hcont : ∀ᵐ x ∂μ, ContinuousOn (f x) K)
    {s : S} (hs : s ∈ K) (hK : ∀ U ∈ 𝓝 s, ν (U ∩ K) ≠ 0) :
    AEMeasurable (fun x => f x s) μ := by
  sorry

end AnalysisBase.Lp
