/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Measurable sets for the restriction of an outer measure

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 1.1(iv) (p. 2): if `μ` is an outer measure (the book's "measure") on `X` and `C ⊆ X`,
every `μ`-measurable set is also `μ ⌞ C`-measurable. Here `μ ⌞ C` is `OuterMeasure.restrict C μ`
(`(μ ⌞ C) A = μ (A ∩ C)`) and "`μ`-measurable" is Carathéodory's condition
`OuterMeasure.IsCaratheodory`.
-/

namespace AnalysisBase.Lp

/-- **Restriction preserves measurable sets** (Evans–Gariepy, Theorem 1.1(iv), p. 2): if `A` is
`μ`-measurable (Carathéodory) for an outer measure `μ` on `X`, then `A` is measurable for the
restricted outer measure `μ ⌞ C`, for every `C ⊆ X`. -/
theorem isCaratheodory_restrict {X : Type*} (μ : MeasureTheory.OuterMeasure X) (C : Set X)
    {A : Set X} (hA : μ.IsCaratheodory A) :
    (MeasureTheory.OuterMeasure.restrict C μ).IsCaratheodory A := by
  intro B
  simp only [MeasureTheory.OuterMeasure.restrict_apply]
  have h := hA (B ∩ C)
  have e1 : B ∩ C ∩ A = B ∩ A ∩ C := by ext x; simp only [Set.mem_inter_iff]; tauto
  have e2 : (B ∩ C) \ A = (B \ A) ∩ C := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [e1, e2] at h
  exact h

end AnalysisBase.Lp
