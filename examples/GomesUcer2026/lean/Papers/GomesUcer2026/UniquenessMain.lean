/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessUps2
import Papers.GomesUcer2026.MaximalUnique

/-!
# Theorem `maximal-u-exists`, item (II): uniqueness of the density (`main.tex` 3836-3860)

`unique_density`: under Assumptions 1, 1⁺ (`StrictMonotoneHG`), 2, and 6 (`TripleDeviation`, with
`1 ≤ D.C`), two MFG-solutions `(m₁, u₁)`, `(m₂, u₂)` on the cylinder model with the bounds of
Theorem `weak.exists` (`FourBounds`, `FifthBound`) have `m₁ = m₂` almost everywhere.

The proof is the paper's: Assumption 6 gives Assumption 5 (`highestOrderFree_of_tripleDeviation`)
and the separated function `f` (`exists_separated_f`); each `uᵢ` is a `StrictTest`
(`strictTest_of_solution`); `upsilontest_wo_mintegr` is applied to `(m₁,u₁,u₂)` and
`(m₂,u₂,u₁)`, and `unique_density_of_tested` sums the two inequalities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m₁ m₂ u₁ u₂ : Q d → ℝ} {gr₁ gr₂ : Q d → E d}
  {τ₁ τ₂ : SignedMeasure (Q d)} {a₁ a₂ bT₁ bT₂ : UnitAddTorus (Fin d) → ℝ}

/-- **Uniqueness of the density** (Theorem `maximal-u-exists`, item (II), `main.tex` 403-421 and
3836-3860). -/
theorem unique_density (hA6 : TripleDeviation D) (hC1 : 1 ≤ D.C) (hstrict : StrictMonotoneHG D)
    (h₁ : IsMFGSolutionCyl D m₁ u₁ gr₁ τ₁ a₁ bT₁) (h₂ : IsMFGSolutionCyl D m₂ u₂ gr₂ τ₂ a₂ bT₂)
    (f₁ : FourBounds T α β m₁ gr₁ τ₁) (f₂ : FourBounds T α β m₂ gr₂ τ₂)
    (g₁ : FifthBound T β D.H gr₁ τ₁) (g₂ : FifthBound T β D.H gr₂ τ₂) :
    ∀ᵐ z ∂cylinderMeasure d T, m₁ z = m₂ z := by
  obtain ⟨hR⟩ := highestOrderFree_of_tripleDeviation D hA6 hC1
  obtain ⟨f, c, hsep⟩ := exists_separated_f D hA6 hC1
  have s₁ := strictTest_of_solution D h₁ f₁ g₁
  have s₂ := strictTest_of_solution D h₂ f₂ g₂
  obtain ⟨i₁, t₁⟩ := upsilontest_wo_mintegr D hR hsep h₁ f₁ g₁ s₂
  obtain ⟨i₂, t₂⟩ := upsilontest_wo_mintegr D hR hsep h₂ f₂ g₂ s₁
  exact unique_density_of_tested D hstrict h₁ h₂ i₁ i₂ t₁ t₂

end Main

end

end Papers.GomesUcer2026
