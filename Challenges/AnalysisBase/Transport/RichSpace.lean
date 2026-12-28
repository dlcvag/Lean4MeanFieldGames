/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Transport.Law
import AnalysisBase.Spec.Transport.RichSpace

/-!
# Challenge: realizing laws on a rich probability space

Target statements for `AnalysisBase.Transport.RichSpace`:

* `AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq`
* `AnalysisBase.Transport.exists_memLp_lawOfFun_eq`
* `AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist`
-/

open MeasureTheory TauCeti Set
open scoped ENNReal

namespace AnalysisBase.Transport

noncomputable section

/-- **Realization of laws.** On a rich probability space, every Borel probability measure on a
standard Borel space is the law of a measurable random variable. -/
theorem IsRichSpace.exists_measurable_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsRichSpace P) {G : Type*}
    [MeasurableSpace G] [StandardBorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    ∃ X : Ω → G, Measurable X ∧ P.map X = μ := by
  sorry

/-- **Surjectivity of the law map on a rich space.** On a rich probability space, every
`μ ∈ 𝒫₂(E)` is the law of some `X ∈ L²(P; E)`. -/
theorem exists_memLp_lawOfFun_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P] (hP : IsRichSpace P)
    (μ : WassersteinSpace 2 E) :
    ∃ (X : Ω → E) (hX : MemLp X 2 P), lawOfFun P X hX = μ := by
  sorry

/-- **Optimal coupling on a rich space.** On a rich probability space, every pair
`μ, ν ∈ 𝒫₂(E)` is the pair of laws of `X, Y ∈ L²(P; E)` with `W₂(μ, ν)² = E‖X - Y‖²`. -/
theorem exists_memLp_lawOfFun_eq_dist {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P] (hP : IsRichSpace P)
    (μ ν : WassersteinSpace 2 E) :
    ∃ (X Y : Ω → E) (hX : MemLp X 2 P) (hY : MemLp Y 2 P),
      lawOfFun P X hX = μ ∧ lawOfFun P Y hY = ν ∧
        dist μ ν ^ 2 = ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  sorry

end

end AnalysisBase.Transport
