/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: existence for the cell problem and the effective Hamiltonian

Targets from `PDEBase.HamiltonJacobi.CellProblemExistence`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Stability of static viscosity supersolutions under locally uniform convergence** (the
counterpart of `isStaticViscositySubsolution_of_tendstoLocallyUniformly`, used in Tran's proof of
Theorem 4.3, `chapter-periodic.tex`, line 321, "by stability results"): if continuous `u k`
converge locally uniformly to `v`, `err k → 0`, `F` is continuous, and each `u k` is a
supersolution of `F + err k = 0`, then `v` is a supersolution of `F = 0`. Proved by reflection
`u ↦ -u` from the subsolution theorem. -/
theorem isStaticViscositySupersolution_of_tendstoLocallyUniformly {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {err : ℕ → ℝ}
    (hu_cont : ∀ k, Continuous (u k))
    (htend : TendstoLocallyUniformly u v Filter.atTop)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hsup : ∀ k, IsStaticViscositySupersolution Ω (fun x r p => F x r p + err k) (u k)) :
    IsStaticViscositySupersolution Ω F v := by
  sorry

/-- **The discounted problem** (Tran, `chapter-periodic.tex`, lines 266–299, equation
`discounted lambda - proof of cell problem`): for a periodic coercive `H` and `p ∈ ℝⁿ`, there
are `C₀` and `K` such that, for every `λ > 0`, the equation `λ v + H(y, p + Dv) = 0` has a
continuous `ℤⁿ`-periodic viscosity solution `v` in `ℝⁿ` with `|λ v| ≤ C₀` and `v` `K`-Lipschitz.
The constants do not depend on `λ`. The solution is the only bounded continuous one (used
below to prove periodicity); it is not part of the statement. For `λ` the book divides by
`λ` and applies Theorem 1.30 to `H(y, p + q)/λ`; here the same is done in
`solution_scale_iff`. -/
theorem IsPeriodicCoerciveHamiltonian.exists_discounted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ (C₀ : ℝ) (K : ℝ≥0), ∀ lam : ℝ, 0 < lam → ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v ∧ IsPeriodic v ∧ LipschitzWith K v ∧ (∀ y, |lam * v y| ≤ C₀) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v := by
  sorry

/-- **Existence half of Theorem 4.3** (Tran, `chapter-periodic.tex`, statement lines 249–252, proof
lines 262–325): for `H` continuous, `ℤⁿ`-periodic in `y` and coercive uniformly in `y`, and every
`p`, there are a constant `c`, a periodic Lipschitz `v` with `v 0 = 0`, and `v` is a viscosity
solution of `H(y, p + Dv) = c` in `ℝⁿ`. The normalization is `v 0 = 0`, as the book's
`w^λ = v^λ - v^λ(0)` gives (the book's `min v = 0` at line 316 is a misprint, row 28 of
`paper_registry/misprints/Tran2021.md`). -/
theorem IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      LipschitzWith K v ∧ IsPeriodic v ∧ v 0 = 0 ∧ IsCellSolution H p c v := by
  sorry

/-- **Theorem 4.3** (Tran, `Cell problem theorem`, `chapter-periodic.tex`, lines 249–252): for
each `p` there is exactly one constant `c` for which the cell problem `H(y, p + Dv) = c` has a
continuous periodic (hence Lipschitz) viscosity solution. Existence is
`exists_isCellConstant`, uniqueness is `isCellConstant_unique`. -/
theorem IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃! c : ℝ, IsCellConstant H p c := by
  sorry

/-- The effective Hamiltonian is a constant of the cell problem (Definition 4.4). -/
theorem isCellConstant_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsCellConstant H p (effectiveHamiltonian hH p) := by
  sorry

/-- The effective Hamiltonian is the only constant of the cell problem (Definition 4.4). -/
theorem effectiveHamiltonian_eq_of_isCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : IsCellConstant H p c) : effectiveHamiltonian hH p = c := by
  sorry

end PDEBase.HamiltonJacobi

end
