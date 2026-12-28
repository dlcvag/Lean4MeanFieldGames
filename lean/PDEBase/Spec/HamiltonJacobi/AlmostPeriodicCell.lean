/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Specification: the almost periodic cell problem and its effective Hamiltonian

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 5 (`chapter-almostperiodic.tex`):
the standing assumptions (lines 105–113), the `δ`-approximate correctors of Theorem 5.7
(lines 238–245) and Definition 5.8 (lines 277–296). The first three definitions were moved here
unchanged from `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted` and
`PDEBase.HamiltonJacobi.AlmostPeriodicCell` on 13 December 2026, and the effective Hamiltonian
keeps its name and value with a body that needs no theorem (`docs/SPEC_CHANGES.md`).

## Main definitions

* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicApproxCorrector`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCellConstant`
* `PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian` -/

set_option autoImplicit false

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The standing assumptions of Chapter 5 (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 105–113, labels `H AP periodic` and
`H AP coercive`): `H` is almost periodic in the space variable `y` in the sense of Definition 5.3,
and `H(y, p) → +∞` as `‖p‖ → ∞` uniformly in `y ∈ ℝⁿ`. -/
structure IsAlmostPeriodicCoerciveHamiltonian {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  almostPeriodic : IsAlmostPeriodicInSpace H
  coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ H y p

/-- `w` is a bounded uniformly continuous viscosity solution of
`c - δ ≤ H(y, p + Dw) ≤ c + δ` in `ℝⁿ` (Tran, `chapter-almostperiodic.tex`, equation
`eq: AP corrector`, line 243). -/
def IsAlmostPeriodicApproxCorrector {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c δ : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Bornology.IsBounded (Set.range w) ∧ UniformContinuous w ∧
    IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - (c + δ)) w ∧
    IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - (c - δ)) w

/-- `c` admits a `δ`-approximate corrector for every `δ > 0` (Tran, Theorem 5.7,
`chapter-almostperiodic.tex`, lines 238–245). -/
def IsAlmostPeriodicCellConstant {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) : Prop :=
  ∀ δ > 0, ∃ w, IsAlmostPeriodicApproxCorrector H p c δ w

/-- **Definition 5.8, effective Hamiltonian in the almost periodic setting** (Tran,
`chapter-almostperiodic.tex`, lines 277–289): `almostPeriodicEffectiveHamiltonian hH p` is the
constant `c` of Theorem 5.7 at `p`, the one for which `δ`-approximate correctors exist for every
`δ > 0`. Under `hH` exactly one such constant exists
(`existsUnique_isAlmostPeriodicCellConstant`); the value is chosen by `Classical.epsilon`, so that
the definition needs no theorem, and it is that constant
(`isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian`). -/
def almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (_hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Classical.epsilon (IsAlmostPeriodicCellConstant H p)

end PDEBase.HamiltonJacobi

end
