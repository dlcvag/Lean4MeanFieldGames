/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: reflexivity and weak compactness of `Lᵖ`
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- On a finite measure space, `Lᵖ` is reflexive for `1 < p < ∞`. -/
theorem reflexive_lp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p μ)) := by
  sorry

/-- On a separable finite measure space, the dual of `Lᵖ` is separable for `1 < p < ∞`. -/
theorem separableSpace_dual_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (Lp ℝ p μ)) := by
  sorry

/-- On a separable finite measure space, for `1 < p < ∞`, every bounded sequence in `Lᵖ` has a
weakly convergent subsequence. -/
theorem exists_subseq_weakly_tendsto_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {u : ℕ → Lp ℝ p μ} (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (x : Lp ℝ p μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x)) := by
  sorry

end AnalysisBase.Lp
