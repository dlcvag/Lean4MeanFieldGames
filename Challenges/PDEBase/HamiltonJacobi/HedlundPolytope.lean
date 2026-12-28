/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: Theorem 8.7, effective Hamiltonians that are the support function of a polytope

Open target for Theorem 8.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-furtherconvex.tex`, lines 508–515, proof lines 517–639), the generalization
of the Hedlund example. The solution module `PDEBase.HamiltonJacobi.HedlundPolytope` does not exist
yet.
-/

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Theorem 8.7** (Tran, `thm:polytope`, `chapter-furtherconvex.tex`, lines 508–515): let
`n ≥ 3` and let `P ⊆ ℝⁿ` be a centrally symmetric polytope with rational vertices and nonempty
interior. Then there is a smooth `ℤⁿ`-periodic function `a : ℝⁿ → (0, ∞)` such that
`H(y, p) = |p| / a(y)` satisfies the standing assumptions of Chapter 4 and its effective
Hamiltonian is `H̄(p) = max_{q ∈ P} p · q` for all `p`.

A polytope with rational vertices is the convex hull of a finite set of rational vectors (its
vertices lie in any such set that has it as hull, and conversely the vertices of the hull of a
finite set `S` lie in `S`); `P = -P` is central symmetry about the origin. The maximum is written
`sSup`, a genuine maximum since `P` is compact and nonempty. The effective Hamiltonian is that of
`effectiveHamiltonian`, for which the assumptions of Chapter 4 are part of the conclusion. -/
theorem exists_smooth_periodic_effectiveHamiltonian_polytope {n : ℕ} (hn : 3 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_fin : S.Finite)
    (hS_rat : ∀ s ∈ S, ∀ i, ∃ r : ℚ, s i = r)
    (hP_symm : ∀ q ∈ convexHull ℝ S, -q ∈ convexHull ℝ S)
    (hP_int : (interior (convexHull ℝ S)).Nonempty) :
    ∃ a : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ a ∧ AnalysisBase.Domains.IsPeriodic a ∧
      (∀ y, 0 < a y) ∧
      ∃ hH : IsPeriodicCoerciveHamiltonian
          (fun (y p : EuclideanSpace ℝ (Fin n)) => ‖p‖ / a y),
        ∀ p : EuclideanSpace ℝ (Fin n),
          effectiveHamiltonian hH p = sSup ((fun q => ⟪p, q⟫) '' convexHull ℝ S) := by
  sorry

end PDEBase.HamiltonJacobi
