/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LaxOleinikSemigroup
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: the weak KAM theorem

Targets from `PDEBase.Control.WeakKAM`, for Theorem 7.5 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-weakkam.tex`, lines 196–214), and the step of its proof that a
cell solution is a fixed point of the Lax–Oleinik semigroup up to drift. Each statement is the
proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace PDEBase.Control

/-- **Weak KAM property of cell solutions** (proof of Theorem 7.5, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 207–214): under
`IsPeriodicTonelli L θ`, if `v` is continuous, `ℤⁿ`-periodic, and solves the cell problem
`hamOfTonelli L y (0 + Dv) = c`, then `laxOleinikSemigroup L t v x + c * t = v x` for all
`t ≥ 0` and `x ∈ ℝⁿ`. -/
theorem laxOleinikSemigroup_of_isCellSolution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hv_cont : Continuous v) (hv_per : AnalysisBase.Domains.IsPeriodic v)
    (hv : PDEBase.HamiltonJacobi.IsCellSolution (hamOfTonelli L) 0 c v) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
      laxOleinikSemigroup L t v x + c * t = v x := by
  sorry

/-- **Theorem 7.5 (Weak KAM Theorem)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, lines 196–214, label `thm: weak KAM theorem`): under
`IsPeriodicTonelli L θ`, there exist a continuous `ℤⁿ`-periodic function `v : ℝⁿ → ℝ` and a real
constant `c` (the book's `H̄(0)`, which the statement leaves existential) such that
`laxOleinikSemigroup L t v x + c * t = v x` for all `t ≥ 0` and `x ∈ ℝⁿ`. -/
theorem exists_weakKAM_solution {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
      Continuous v ∧ AnalysisBase.Domains.IsPeriodic v ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n),
          laxOleinikSemigroup L t v x + c * t = v x := by
  sorry

end PDEBase.Control

end
