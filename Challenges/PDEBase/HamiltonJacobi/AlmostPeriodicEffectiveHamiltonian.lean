/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell

/-!
# Challenge: inf-sup formulas and bounds for the almost periodic effective Hamiltonian

Targets from `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`, for Theorem 5.13 and
Corollary 5.14 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-almostperiodic.tex`, lines 523–584). Each statement is the proved one, with `sorry` for
its proof.
-/

set_option autoImplicit false

open scoped NNReal

namespace PDEBase.HamiltonJacobi

/-- **Theorem 5.13, infimum formula** (Tran, `thm: AP formula H bar 1`,
`chapter-almostperiodic.tex`, lines 523–530, proof lines 539–560): `H̄(p)` is the greatest lower
bound of the levels `c` for which `H(y, p + Dv) ≤ c` has a bounded uniformly continuous viscosity
subsolution in `ℝⁿ`. Stated with `IsGLB` so no junk value occurs. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB
      {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
        IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  sorry

/-- **Theorem 5.13, supremum formula** (Tran, `thm: AP formula H bar 1`,
`chapter-almostperiodic.tex`, lines 523–530, proof lines 539–560): `H̄(p)` is the least upper
bound of the levels `c` for which `H(y, p + Dv) ≥ c` has a bounded uniformly continuous viscosity
supersolution in `ℝⁿ`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isLUB_almostPeriodicEffectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsLUB
      {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        Bornology.IsBounded (Set.range v) ∧ UniformContinuous v ∧
        IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  sorry

/-- **Theorem 5.13, `BUC ∩ Lip` variant** (Tran, `chapter-almostperiodic.tex`, lines 532–537):
restricting to Lipschitz subsolutions yields the exact same infimum `H̄(p)`, since coercivity
makes every subsolution Lipschitz (`exists_lipschitz_of_subsolution`). -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_lipschitz
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB
      {c : ℝ | ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0),
        Bornology.IsBounded (Set.range v) ∧ LipschitzWith L v ∧
        IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v}
      (almostPeriodicEffectiveHamiltonian hH p) := by
  sorry

/-- **Corollary 5.14, rough bounds** (Tran, `cor: AP bound H bar`, `chapter-almostperiodic.tex`,
statement lines 566–574, proof lines 577–584): `⨅ y, H y p ≤ H̄(p) ≤ ⨆ y, H y p`. Proved by
testing Theorem 5.13 with `φ ≡ 0`, with `BddBelow` and `BddAbove` supplied by `exists_bound`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    (⨅ y, H y p) ≤ almostPeriodicEffectiveHamiltonian hH p ∧
      almostPeriodicEffectiveHamiltonian hH p ≤ ⨆ y, H y p := by
  sorry

/-- **Corollary 5.14, coercivity of `H̄`** (Tran, `cor: AP bound H bar`,
`chapter-almostperiodic.tex`, lines 566–584): `H̄(p) → +∞` as `‖p‖ → ∞`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_coercive
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ →
      M ≤ almostPeriodicEffectiveHamiltonian hH p := by
  sorry

end PDEBase.HamiltonJacobi
