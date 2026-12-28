/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Specification: the cell problem and the effective Hamiltonian

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 4: the standing assumptions
(`chapter-periodic.tex`, lines 68–77), the cell problem (line 228) and Definition 4.4
(lines 255–259). Periodic functions on `ℝⁿ` stand for functions on the torus.

## Main definitions

* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`
* `PDEBase.HamiltonJacobi.IsCellSolution`
* `PDEBase.HamiltonJacobi.IsCellConstant`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian`
* `PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian`,
  `PDEBase.HamiltonJacobi.normPotentialHamiltonian`: the one-dimensional Hamiltonians of
  Example 4.17 and Proposition 4.44.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

/-- **Basic assumptions of Chapter 4** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-periodic.tex`, lines 68–77, labels `H periodic` and `H coercive`):
`H` is continuous, `ℤⁿ`-periodic in the first variable, and `H(y, p) → +∞` as `‖p‖ → ∞`
uniformly in `y`: for every `M` there is `R` with `H y p ≥ M` whenever `‖p‖ ≥ R`. -/
structure IsPeriodicCoerciveHamiltonian {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  continuous : Continuous (Function.uncurry H)
  periodic : ∀ (k : Fin n → ℤ) (y p : EuclideanSpace ℝ (Fin n)),
    H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) p = H y p
  coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p

/-- **The cell problem** `H(y, p + Dv(y)) = c` in `ℝⁿ` (Tran, `chapter-periodic.tex`,
line 228, label `Lec31-Cell`): `v` is a static viscosity solution of it. Continuity and
periodicity of `v` are kept outside, as for the static definitions. -/
def IsCellSolution {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsStaticViscositySolution Set.univ (fun y _ q => H y (p + q) - c) v

/-- **Definition 4.4, the constant of the cell problem** (Tran, `chapter-periodic.tex`,
lines 255–259): `c` is a constant for which the cell problem at `p` has a continuous
`ℤⁿ`-periodic viscosity solution. Theorem 4.3 says that exactly one such `c` exists, and it is
`H̄(p)`. The book asks for a Lipschitz solution on the torus; for a periodic coercive `H` a
continuous periodic solution is Lipschitz, so the two readings agree. -/
def IsCellConstant {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ IsPeriodic v ∧ IsCellSolution H p c v

/-- **The effective Hamiltonian** (Tran, Definition 4.4, `chapter-periodic.tex`, lines 255–259):
`H̄(p)` is the constant `c` for which the cell problem at `p` has a continuous periodic viscosity
solution. The argument `hH` records the assumptions of Chapter 4, under which exactly one such
constant exists (Theorem 4.3, `existsUnique_isCellConstant`); the value is chosen by
`Classical.epsilon`, so that the definition needs no theorem, and it is that constant
(`isCellConstant_effectiveHamiltonian`, `effectiveHamiltonian_eq_of_isCellConstant`). -/
def effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (_hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Classical.epsilon (IsCellConstant H p)

/-- The Hamiltonian `H(y, p) = |p|² - V(y)` of Example 4.17 (Tran, `chapter-periodic.tex`,
lines 1058–1074), in dimension one: `V` is a function on `ℝ`, read on `ℝ¹ = EuclideanSpace ℝ
(Fin 1)` through the coordinate. -/
def quadraticPotentialHamiltonian (V : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun y p => ‖p‖ ^ 2 - V (y 0)

/-- The Hamiltonian `H(y, p) = |p| - V(y)` of Proposition 4.44 (Tran, `chapter-periodic.tex`,
lines 2875–2891), in dimension one. -/
def normPotentialHamiltonian (V : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun y p => ‖p‖ - V (y 0)

end PDEBase.HamiltonJacobi

end
