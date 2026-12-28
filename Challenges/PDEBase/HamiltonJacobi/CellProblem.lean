/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: the uniqueness of the cell constant

Targets from `PDEBase.HamiltonJacobi.CellProblem`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Uniqueness half of Theorem 4.3** (Tran, `chapter-periodic.tex`, statement lines 249–252,
proof lines 326–344): at most one constant `c` is a constant of the cell problem at `p`. -/
theorem isCellConstant_unique {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ}
    (h₁ : IsCellConstant H p c₁) (h₂ : IsCellConstant H p c₂) : c₁ = c₂ := by
  sorry

end PDEBase.HamiltonJacobi

end
