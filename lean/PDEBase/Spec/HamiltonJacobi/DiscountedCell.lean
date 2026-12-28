/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Specification: the discounted cell solution

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 4.7: the discounted cell problem
`λ v + H(y, p + Dv) = 0` and its unique solution `v^λ(y, p)` (`chapter-periodic.tex`,
lines 2431–2434).

## Main definitions

* `PDEBase.HamiltonJacobi.discountedCellSolution`
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **The discounted cell solution `v^λ(·, p)`** (Tran, `chapter-periodic.tex`, line 2434): for
`λ > 0`, the bounded continuous viscosity solution of `λ v + H(y, p + Dv) = 0` in `ℝⁿ`, which is
unique under `hH` (`IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution`); it is `0`
when `lam ≤ 0`. The solution is chosen by `Classical.epsilon`, so that the definition needs no
theorem, and under `hH` it is that unique solution (`continuous_discountedCellSolution`,
`isStaticViscositySolution_discountedCellSolution`, `eq_discountedCellSolution`). -/
def discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (_hH : IsPeriodicCoerciveHamiltonian H) (lam : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  if 0 < lam then
    Classical.epsilon fun v : EuclideanSpace ℝ (Fin n) → ℝ =>
      Continuous v ∧ Bornology.IsBounded (Set.range v) ∧
        IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v
  else 0

end PDEBase.HamiltonJacobi

end
