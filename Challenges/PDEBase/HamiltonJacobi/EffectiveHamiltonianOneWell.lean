/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: the effective Hamiltonian of a one-well Hamiltonian with a large potential

Open targets for Corollary 4.33 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-periodic.tex`, lines 1750–1813), for separable Hamiltonians
`H(p) - V(y)`. The solution module `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell` is planned
by the packet `TRAN-NONCONVEX-ONE-WELL`, whose names and settings are used here.

The hypothesis `H₂ < 0` off `U` of the book's display `eq: H bar nonconvex simplest case 2` is read
as `H₂ < 0` off the closure of `U` (misprint 35 of `paper_registry/misprints/Tran2021.md`, finding
`TRAN-THM-4-28-CLOSURE`): as printed it contradicts the continuity of `H₂`.
-/

set_option autoImplicit false

open Set Filter AnalysisBase.Domains

namespace PDEBase.HamiltonJacobi

/-- **Corollary 4.33, the formula** (Tran, `cor:rep3`, `chapter-periodic.tex`, statement
lines 1750–1762, proof lines 1774–1813). Let `H, H₁, H₂ : ℝⁿ → ℝ` satisfy the hypotheses of
Theorem 4.28 except the quasiconcavity of `H₂`: `min H = 0`; `{H = 0}` is the boundary of a
bounded open set `U`; `H` is even; `H = max H₁ H₂`; `H₁` is continuous, coercive, quasiconvex and
even, `H₁ = H` off `U` and `H₁ < 0` in `U`; `H₂` is continuous and even, `H₂ = H` in `U`,
`H₂ < 0` off the closure of `U` (the corrected reading, misprint 35, finding
`TRAN-THM-4-28-CLOSURE`) and `H₂ → -∞`. Let `V` be continuous and `ℤⁿ`-periodic with a minimum
point `y₀` and a maximum point `y₁`, and assume `osc V = V y₁ - V y₀ ≥ max_Ū H`. Then the
effective Hamiltonian of `H(p) - V(y)` is `max (H̄₁ p) (-min V)`, with `H̄₁` that of
`H₁(p) - V(y)`.

Coercivity and continuity of `H` and `H₁` are carried by `hHV` and `hH₁V`, the basic assumptions of
Chapter 4 for the two separable Hamiltonians. The book's `U` is a bounded domain; connectedness is
not used, so it is left out. The book's `max_Ū H = max H₂` is a consequence, not a hypothesis. -/
theorem effectiveHamiltonian_eq_max_of_large_oscillation {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Tendsto H₂ (cocompact _) atBot)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))
    (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hHV p = max (effectiveHamiltonian hH₁V p) (-V y₀) := by
  sorry

/-- **Corollary 4.33, quasiconvexity** (Tran, `cor:rep3`, `chapter-periodic.tex`,
lines 1750–1762, "in particular"): under the hypotheses of
`effectiveHamiltonian_eq_max_of_large_oscillation`, the effective Hamiltonian of `H(p) - V(y)` is
level-set quasiconvex on `ℝⁿ`. The book derives it from the formula and the quasiconvexity of
`H̄₁`, the second half of Corollary 4.19, which it leaves as an exercise
(`chapter-periodic.tex`, lines 1160–1164). -/
theorem quasiconvexOn_effectiveHamiltonian_of_large_oscillation {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Tendsto H₂ (cocompact _) atBot)
    (hV : Continuous V) (hVp : IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₀ : ∀ y, V y₀ ≤ V y) (hy₁ : ∀ y, V y ≤ V y₁)
    (hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y)) :
    QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV) := by
  sorry

end PDEBase.HamiltonJacobi
