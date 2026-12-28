/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesRicciardi2026.Spec.Definitions
import Papers.GomesRicciardi2026.BoundaryHolderCorollaries
import Papers.GomesRicciardi2026.LateralHolderCorollaries
import Papers.GomesRicciardi2026.TerminalBarrierMin

/-!
# The rectangular theorem of Gomes and Ricciardi, in the challenge's statement

The solution module of the paper `GomesRicciardi2026`, modelled on the
solution module of `GomesUcer2026`. It imports the definitions of the challenge as
`Papers.GomesRicciardi2026.Spec.Definitions` (an identical copy) and never the challenge itself.

* `thm_mainalt_uniqueness`: the uniqueness half of `thm:mainalt` (`final_version.tex` 2410–2417),
  under exactly the name and signature of the challenge's theorem. It is proved by
  `uniqueness_weak_unconditional` (`BoundaryHolderCorollaries.lean`).
* `thm_mainalt_existence`: the existence half, under exactly the name and signature of the
  challenge's theorem. It is proved by `exists_weak_solution_of_minimizer`
  (`ExistenceMFGAssemble.lean`) applied to a minimizer of the relaxed problem that attains the
  terminal datum, `exists_relaxed_minimizer_terminal_eq` (`TerminalBarrierMin.lean`), so the
  terminal condition is the paper's `u(T) = u_T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set

namespace GomesRicciardiChallenge

section Theorems

variable {N : ℕ} (a b : Point N) (T : ℝ) (H : Point N → Point N → ℝ)
  (Hp : Point N → Point N → Point N) (f : ℝ → Point N → ℝ → ℝ)
  (m0 : Point N → ℝ) (j : SpaceTime N → ℝ) (uT : Point N → ℝ) (q r C Cd : ℝ)

/-- Existence of a weak solution `(u,m) ∈ BV × L^q` of Problem `problem_mfg` on a box, under
`hp`, `hp3`, `hp4`, `hprect`, `item6.5`, `item7`. The hypothesis `huniq` is part of the challenge's
signature and is not used by the proof. -/
theorem thm_mainalt_existence
    (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    (heven : HypothesisEven a b H)
    (hholder : HypothesisHolder a b H q r)
    (huniq : HypothesisUniqueness N q r) :
    ∃ (u m : SpaceTime N → ℝ) (g : SpaceTime N → Point N) (τ : SignedMeasure (SpaceTime N))
      (u0 uEnd : Point N → ℝ) (uLat : SpaceTime N → ℝ),
      IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat := by
  obtain ⟨d, hd, hmin, hT⟩ := exists_relaxed_minimizer_terminal_eq hp hpos heven hholder
  exact exists_weak_solution_of_minimizer hp hpos heven hholder (boundaryHolder hp heven hholder)
    hd hmin hT

/-- Uniqueness: the density is unique a.e., and the value function is unique a.e. on `{m₁ > 0}`
(2414–2416). The witnesses are arbitrary; they are determined by `u` up to null sets. -/
theorem thm_mainalt_uniqueness
    (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    (heven : HypothesisEven a b H)
    (hholder : HypothesisHolder a b H q r)
    (huniq : HypothesisUniqueness N q r)
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), 0 < m₁ z → u₁ z = u₂ z :=
  uniqueness_weak_unconditional hp hpos heven hholder huniq h₁ h₂

end Theorems

end GomesRicciardiChallenge

end
