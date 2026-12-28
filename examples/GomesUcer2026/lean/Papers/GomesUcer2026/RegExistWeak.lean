/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistExists
import Papers.GomesUcer2026.WeakExistence

/-!
# Weak existence, unconditionally on the cylinder model

Gomes and Üçer, Theorem `weak.exists` (`main.tex` 352–367). `weak_exists_of_regularized` takes the
existence of the regularized solutions as a hypothesis; `regularized_exists`
(`prop:regularized-solutions`) provides it for every `ε > 0`, so `weak_exists` has no hypothesis
beyond the standing data `D` and the alternative `A`/`B` (`onH.Lagrangianlowerbound` or
`onm0.lowerbound`) of the paper.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Weak

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **Weak existence** (`main.tex` 352–367) on the library's cylinder model, with no hypothesis on
the existence of the regularized solutions. -/
theorem weak_exists (hAB : Alternative D) :
    ∃ (m u : Q d → ℝ) (grad : Q d → E d) (τ : SignedMeasure (Q d))
        (a bT : UnitAddTorus (Fin d) → ℝ),
      FiniteVI T D.H D.G D.m₀ (terminalValue D) m u grad τ a bT ∧
      FourBounds T α β m grad τ ∧
      (DensityDeviation D → FifthBound T β D.H grad τ) :=
  weak_exists_of_regularized D hAB fun _ hε _ => regularized_exists D hε

end Weak

end

end Papers.GomesUcer2026
