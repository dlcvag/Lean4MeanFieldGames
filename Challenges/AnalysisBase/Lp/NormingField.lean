/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A norming field for pairs of `L¹` functions

Independent contract. On a σ-finite measure space, a linear subspace `S` of `L¹(μ)²` and a pair
`G` have a norming field `Z` with `|Z| ≤ 1` almost everywhere, annihilating `S`, whose pairing
with `G` is, up to any `ε`, the Euclidean `L¹` distance of `G` to `S`. This is the Hahn–Banach
theorem on `L¹(μ)²/S` with the Euclidean norm, combined with the duality of `L¹` and `L^∞`.
Standard: the Hahn–Banach theorem (Brezis, Chapter 1) and the duality of `L¹` and `L^∞`
(Brezis, Theorem 4.14, printed p. 99; `brezisFunctionalAnalysisSobolev2010`).
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **Norming field for pairs of `L¹` functions.** For a linear subspace `S` of `L¹(μ)²` and
`G ∈ L¹(μ)²` there is a field `Z = (Z₁, Z₂)` with `|Z| ≤ 1` a.e., annihilating `S`, whose pairing
with `G` is the Euclidean distance of `G` to `S`: for every `ε > 0` some `s ∈ S` has
`∫ |G + s| ≤ ∫ Z · G + ε`, where `|·|` is the Euclidean norm of `ℝ²`. -/
theorem exists_norming_field (S : Submodule ℝ (Lp ℝ 1 μ × Lp ℝ 1 μ)) (G : Lp ℝ 1 μ × Lp ℝ 1 μ) :
    ∃ Z₁ Z₂ : α → ℝ, AEStronglyMeasurable Z₁ μ ∧ AEStronglyMeasurable Z₂ μ ∧
      (∀ᵐ x ∂μ, Z₁ x ^ 2 + Z₂ x ^ 2 ≤ 1) ∧
      (∀ s ∈ S, ∫ x, (Z₁ x * s.1 x + Z₂ x * s.2 x) ∂μ = 0) ∧
      ∀ ε > 0, ∃ s ∈ S, ∫ x, √(((G + s).1 x) ^ 2 + ((G + s).2 x) ^ 2) ∂μ ≤
        ∫ x, (Z₁ x * G.1 x + Z₂ x * G.2 x) ∂μ + ε := by
  sorry

end AnalysisBase.Lp
