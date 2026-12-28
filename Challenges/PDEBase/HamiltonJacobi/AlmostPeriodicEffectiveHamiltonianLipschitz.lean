/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell

/-!
# Challenge: Corollary 5.16, the almost periodic `H̄` is locally Lipschitz

Open target for Corollary 5.16 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-almostperiodic.tex`, lines 618–627). The solution module
`PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianLipschitz` does not exist yet.
-/

set_option autoImplicit false

open Set Metric

namespace PDEBase.HamiltonJacobi

/-- **Corollary 5.16** (Tran, `cor: AP H bar locally Lipschitz`, `chapter-almostperiodic.tex`,
lines 618–627): under the standing assumptions of Chapter 5, if for every `R > 0` there is
`C_R > 0` with `|H(y, p) - H(y, q)| ≤ C_R |p - q|` for all `y` and all `p, q ∈ B(0, R)`, then the
almost periodic effective Hamiltonian `H̄` is locally Lipschitz.

The book proves it by the argument of Theorem 5.15, where the modulus `ω_R` is now linear: "it is
clear from the above proof". `LocallyLipschitz` is Mathlib's: every point has a neighbourhood on
which `H̄` is Lipschitz. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian
    {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H)
    (hLip : ∀ R > 0, ∃ C : ℝ, 0 < C ∧ ∀ (y : EuclideanSpace ℝ (Fin n))
      (p q : EuclideanSpace ℝ (Fin n)), p ∈ ball 0 R → q ∈ ball 0 R →
        |H y p - H y q| ≤ C * ‖p - q‖) :
    LocallyLipschitz (almostPeriodicEffectiveHamiltonian hH) := by
  sorry

end PDEBase.HamiltonJacobi
