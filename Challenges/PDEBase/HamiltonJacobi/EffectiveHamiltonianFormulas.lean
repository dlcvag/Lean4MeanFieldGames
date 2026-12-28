/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: the effective Hamiltonian as an infimum and a supremum

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.11, first formula** (Tran, `General representation for effective H`,
`chapter-periodic.tex`, statement lines 742-749, proof lines 751-771): `H̄(p)` is the least level
`c` such that some continuous periodic `v` is a viscosity subsolution of `H(y, p + Dv) ≤ c` in
`ℝⁿ`. The book writes `v ∈ C(𝕋ⁿ)`, which is a continuous `ℤⁿ`-periodic function on `ℝⁿ`. -/
theorem IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsLeast {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ IsPeriodic v ∧
      IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (effectiveHamiltonian hH p) := by
  sorry

/-- **Theorem 4.11, second formula** (Tran, `General representation for effective H`,
`chapter-periodic.tex`, statement lines 742-749, proof lines 751-771, "the other part follows in a
similar way"): `H̄(p)` is the greatest level `c` such that some continuous periodic `v` is a
viscosity supersolution of `H(y, p + Dv) ≥ c` in `ℝⁿ`. -/
theorem IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsGreatest {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ IsPeriodic v ∧
      IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (effectiveHamiltonian hH p) := by
  sorry

end PDEBase.HamiltonJacobi

end
