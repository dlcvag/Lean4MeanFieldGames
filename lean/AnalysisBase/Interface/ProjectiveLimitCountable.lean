/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable

/-!
# Interface to TauCeti's Kolmogorov extension theorem on countable index types

Thin interface layer restating `TauCeti.Measure.exists_isProjectiveLimit_of_countable`, from
`TauCeti/MeasureTheory/Measure/ProjectiveLimit/Countable.lean`, in
`AnalysisBase.Stochastic.Upstream`. Nothing is proved here: library modules build the laws of
Brownian motion at countably many times, a step in constructing Brownian motion, without
importing TauCeti directly. Mathlib has the uniqueness of a projective limit
(`MeasureTheory.IsProjectiveLimit.unique`), but at the pinned version it has the existence only
for products of measures and for `ℕ`-indexed kernels.
-/

open MeasureTheory

namespace AnalysisBase.Stochastic.Upstream

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **Kolmogorov's extension theorem on a countable index type.** A projective family of
probability measures on the finite subproducts of a countable family of standard Borel spaces is
the family of finite-dimensional marginals of a probability measure on the whole product. -/
theorem exists_isProjectiveLimit_of_countable [Countable ι] [∀ i, StandardBorelSpace (X i)]
    (P : ∀ I : Finset ι, Measure (∀ i : I, X i)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P :=
  TauCeti.Measure.exists_isProjectiveLimit_of_countable P hP

end AnalysisBase.Stochastic.Upstream
