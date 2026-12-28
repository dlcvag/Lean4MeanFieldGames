/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell

/-!
# Challenge: oscillation of almost periodic discounted solutions

Targets from `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted`, for Proposition 5.5 of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-almostperiodic.tex`,
lines 167–229). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

namespace PDEBase.HamiltonJacobi

/-- **Proposition 5.5, pointwise form** (Tran, `pro: AP osc`, `chapter-almostperiodic.tex`,
statement lines 167–175, proof lines 178–229): under the standing assumptions of Chapter 5, for
any family `v lam` (`λ > 0`) of bounded continuous viscosity solutions of
`λ w + H(y, p + Dw) = 0` in `ℝⁿ`, `λ |v lam y - v lam 0|` tends to `0` as `λ → 0⁺`, uniformly
in `y`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ lam : ℝ, 0 < lam →
      Continuous (v lam) ∧ Bornology.IsBounded (Set.range (v lam)) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) (v lam)) :
    ∀ ε > 0, ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) lam₀, ∀ y : EuclideanSpace ℝ (Fin n),
      lam * |v lam y - v lam 0| ≤ ε := by
  sorry

/-- **Proposition 5.5** (Tran, `pro: AP osc`, `chapter-almostperiodic.tex`, statement lines
167–175, proof lines 178–229): under the standing assumptions of Chapter 5, for any family
`v lam` (`λ > 0`) of bounded continuous viscosity solutions of `λ w + H(y, p + Dw) = 0` in `ℝⁿ`,
`λ * ⨆ y, |v lam y - v lam 0| → 0` as `λ → 0⁺`. The supremum is of a bounded family, so it is not
a junk value. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.tendsto_discounted_osc {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ lam : ℝ, 0 < lam →
      Continuous (v lam) ∧ Bornology.IsBounded (Set.range (v lam)) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) (v lam)) :
    Filter.Tendsto
      (fun lam => lam * ⨆ y : EuclideanSpace ℝ (Fin n), |v lam y - v lam 0|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

end PDEBase.HamiltonJacobi
