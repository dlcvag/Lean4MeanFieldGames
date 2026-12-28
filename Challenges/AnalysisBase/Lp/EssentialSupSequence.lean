/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: a countable sequence realizing the essential supremum of a bounded family
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.Lp

/-- **A sequence realizing the essential supremum.** On a finite measure space, let `ℱ` be a
nonempty family of almost everywhere measurable real functions, all bounded above almost
everywhere by one function `B`. Then there are `f n ∈ ℱ` whose running maxima
`max (f 0 x) … (f n x)` converge almost everywhere to an almost everywhere measurable `fs` with
`g ≤ fs` almost everywhere for every `g ∈ ℱ`. -/
theorem exists_seq_runningMax_tendsto_ae_upper {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (ℱ : Set (X → ℝ)) (hne : ℱ.Nonempty)
    (hm : ∀ f ∈ ℱ, AEMeasurable f μ) (hB : ∃ B : X → ℝ, ∀ f ∈ ℱ, ∀ᵐ x ∂μ, f x ≤ B x) :
    ∃ (f : ℕ → X → ℝ) (fs : X → ℝ), (∀ n, f n ∈ ℱ) ∧ AEMeasurable fs μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => f k x)) atTop (𝓝 (fs x))) ∧
      ∀ g ∈ ℱ, ∀ᵐ x ∂μ, g x ≤ fs x := by
  sorry

/-- **An element dominating a family.** On a finite measure space, let `𝒰 ⊆ 𝒮` be sets of real
functions such that `𝒰` is nonempty, the members of `𝒮` are almost everywhere measurable and
bounded above almost everywhere by one function, `𝒰` is closed under `u ⊔ s` for `u ∈ 𝒰` and
`s ∈ 𝒮`, and `𝒰` contains every real-valued almost everywhere limit of a pointwise monotone
sequence in `𝒰`. Then some `u* ∈ 𝒰` dominates every member of `𝒮` almost everywhere.

Apply `exists_seq_runningMax_tendsto_ae_upper` to `𝒮`: `vₙ = max(u₀, f 0, …, f n) ∈ 𝒰`
increases to `u*`. -/
theorem exists_mem_ae_dominating {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (U S : Set (X → ℝ)) (hUS : U ⊆ S) (hne : U.Nonempty)
    (hm : ∀ s ∈ S, AEMeasurable s μ) (hB : ∃ B : X → ℝ, ∀ s ∈ S, ∀ᵐ x ∂μ, s x ≤ B x)
    (hUmax : ∀ u ∈ U, ∀ s ∈ S, u ⊔ s ∈ U)
    (hUlim : ∀ (v : ℕ → X → ℝ) (w : X → ℝ), (∀ n, v n ∈ U) →
      (∀ x, Monotone fun n => v n x) →
      (∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (w x))) → w ∈ U) :
    ∃ ustar ∈ U, ∀ s ∈ S, ∀ᵐ x ∂μ, s x ≤ ustar x := by
  sorry

end AnalysisBase.Lp
