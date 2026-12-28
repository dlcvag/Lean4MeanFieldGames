/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell

/-!
# Challenge: the almost periodic cell problem and the effective Hamiltonian

Targets from `PDEBase.HamiltonJacobi.AlmostPeriodicCell`, for Theorem 5.7 and Definition 5.8 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-almostperiodic.tex`,
lines 238–296). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

namespace PDEBase.HamiltonJacobi

/-- **Theorem 5.7** (Tran, `thm: AP H bar`, `chapter-almostperiodic.tex`, lines 238–245): under
the standing assumptions of Chapter 5, for each `p ∈ ℝⁿ` there is exactly one constant `c ∈ ℝ`
such that, for every `δ > 0`, `c - δ ≤ H(y, p + Dw) ≤ c + δ` has a bounded uniformly continuous
viscosity solution `w` in `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃! c : ℝ, IsAlmostPeriodicCellConstant H p c := by
  sorry

/-- **Definition 5.8 is well posed** (Tran, `chapter-almostperiodic.tex`, lines 277–289):
`almostPeriodicEffectiveHamiltonian hH p` is the constant of Theorem 5.7, so `δ`-approximate
correctors exist at that level for every `δ > 0`. -/
theorem isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsAlmostPeriodicCellConstant H p (almostPeriodicEffectiveHamiltonian hH p) := by
  sorry

/-- **Definition 5.8, uniqueness** (Tran, `chapter-almostperiodic.tex`, lines 277–289): any
constant with `δ`-approximate correctors for every `δ > 0` is
`almostPeriodicEffectiveHamiltonian hH p`. -/
theorem almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : IsAlmostPeriodicCellConstant H p c) :
    almostPeriodicEffectiveHamiltonian hH p = c := by
  sorry

end PDEBase.HamiltonJacobi
