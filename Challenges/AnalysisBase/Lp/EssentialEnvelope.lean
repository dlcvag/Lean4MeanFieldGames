/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Essential Suprema of Families of Measurable Functions

Independent challenge statements for `AnalysisBase.Lp.EssentialEnvelope`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.Lp

/-- **Existence of the essential supremum** (Bogachev, *Measure Theory*, Theorem 4.7.1). -/
theorem exists_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {f : ι → α → EReal} (hf : ∀ i, Measurable (f i)) :
    ∃ g : α → EReal, Measurable g ∧ (∀ i, f i ≤ᵐ[μ] g) ∧
      ∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h := by
  sorry

/-- **Countable-subfamily realization of the essential supremum** (Bogachev, Theorem 4.7.1). -/
theorem exists_countable_subfamily_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty ι] {f : ι → α → EReal}
    (hf : ∀ i, Measurable (f i)) :
    ∃ u : ℕ → ι,
      Measurable (fun x => ⨆ n : ℕ, f (u n) x) ∧
      (∀ i, f i ≤ᵐ[μ] fun x => ⨆ n : ℕ, f (u n) x) ∧
      (∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → (fun x => ⨆ n : ℕ, f (u n) x) ≤ᵐ[μ] h) ∧
      ∀ x, Tendsto (fun n : ℕ => ⨆ k ≤ n, f (u k) x) atTop (𝓝 (⨆ n : ℕ, f (u n) x)) := by
  sorry

/-- **Directed-family realization of the essential supremum** (Bogachev, Theorem 4.7.1). -/
theorem exists_monotone_seq_essential_supremum_ereal {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty ι] {f : ι → α → EReal}
    (hf : ∀ i, Measurable (f i))
    (hdir : ∀ i j : ι, ∃ k : ι, f i ≤ᵐ[μ] f k ∧ f j ≤ᵐ[μ] f k) :
    ∃ (v : ℕ → ι) (g : α → EReal),
      Measurable g ∧
      (∀ i, f i ≤ᵐ[μ] g) ∧
      (∀ h : α → EReal, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h) ∧
      (∀ n : ℕ, f (v n) ≤ᵐ[μ] f (v (n + 1))) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => f (v n) x) atTop (𝓝 (g x)) := by
  sorry

/-- **Finite-valued countable-subfamily realization under a finite upper bound**. -/
theorem exists_countable_subfamily_essential_supremum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty ι] {f : ι → α → ℝ}
    (hf : ∀ i, Measurable (f i)) {B : α → ℝ}
    (hbdd : ∀ i, f i ≤ᵐ[μ] B) :
    ∃ (u : ℕ → ι) (g : α → ℝ),
      Measurable g ∧
      (∀ i, f i ≤ᵐ[μ] g) ∧
      g ≤ᵐ[μ] B ∧
      (∀ h : α → ℝ, (∀ i, f i ≤ᵐ[μ] h) → g ≤ᵐ[μ] h) ∧
      ∀ᵐ x ∂μ, Tendsto
        (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => f (u k) x))
        atTop (𝓝 (g x)) := by
  sorry

end AnalysisBase.Lp
