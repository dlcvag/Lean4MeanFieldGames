/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: the effective Hamiltonian of a convex Hamiltonian

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.13, the inf-max formula** (Tran, `sup-inf formula`, `chapter-periodic.tex`,
statement lines 908–915, proof lines 918–966): for convex `H`, `H̄(p)` is the infimum, over `C¹`
periodic `φ`, of the maximum of `H(y, p + Dφ(y))`. The maximum over `y` is expressed as the set of
upper bounds `c` of `y ↦ H(y, p + Dφ(y))`, so the infimum is that of the maxima and neither the
set nor the infimum is a junk value (`IsGLB` says `H̄(p)` is the greatest lower bound; the set is
nonempty, as `φ = 0` shows). `effectiveHamiltonian_eq_iInf_iSup` states it with `⨅` and `⨆`. -/
theorem IsPeriodicCoerciveHamiltonian.isGLB_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsGLB {c : ℝ | ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ ∧ IsPeriodic φ ∧
      ∀ y, H y (p + gradient φ y) ≤ c} (effectiveHamiltonian hH p) := by
  sorry

/-- **Theorem 4.13**, with the maximum written as a supremum (Tran, `sup-inf formula`,
`chapter-periodic.tex`, lines 908–915): `H̄(p) = ⨅ φ, ⨆ y, H(y, p + Dφ(y))` over `C¹` periodic
`φ`. Each supremum is over a bounded set, since `y ↦ H(y, p + Dφ(y))` is continuous and periodic,
so it is the maximum. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_eq_iInf_iSup {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hH p =
      ⨅ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // ContDiff ℝ 1 φ ∧ IsPeriodic φ},
        ⨆ y, H y (p + gradient φ.1 y) := by
  sorry

/-- **Theorem 4.14** (Tran, `thm: H bar convex`, `chapter-periodic.tex`, statement lines 973–977,
proof lines 979–995): for convex `H`, the effective Hamiltonian is convex. The book writes the
midpoint inequality; the Lean statement is `ConvexOn` on `ℝⁿ`, which for the continuous `H̄` is the
same. The proof takes the convex combination `a φ + b ψ` of almost-optimal test functions, as in
the book, with weights `a, b` in place of `1/2`. -/
theorem IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) :
    ConvexOn ℝ Set.univ (effectiveHamiltonian hH) := by
  sorry

/-- **Corollary 4.15** (Tran, `coro: formula H bar a.e.`, `chapter-periodic.tex`, statement lines
999–1006): for convex `H`, `H̄(p)` is the least `c` for which some Lipschitz periodic `v` satisfies
`H(y, p + Dv(y)) ≤ c` almost everywhere. The book writes `inf`; the set is stated with `IsLeast`,
which says the infimum is attained, as the book's proof shows (the Lipschitz cell solution). -/
theorem IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian_ae {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (p : EuclideanSpace ℝ (Fin n)) :
    IsLeast {c : ℝ | ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, (∃ K : ℝ≥0, LipschitzWith K v) ∧
      IsPeriodic v ∧ ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c}
      (effectiveHamiltonian hH p) := by
  sorry

/-- **Theorem 4.18** (Tran, `chapter-periodic.tex`, statement lines 1170–1174, proof lines
1175–1182): if `H` is convex and `H(y, ·)` is even for every `y`, then `H̄` is even. (That `H̄` is
convex is `convexOn_effectiveHamiltonian`.) -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (heven : ∀ y p, H y (-p) = H y p) (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hH (-p) = effectiveHamiltonian hH p := by
  sorry

/-- The mechanical Hamiltonian `½|p|² − V(y)` with `V` continuous and periodic satisfies the
basic assumptions of Chapter 4. -/
theorem isPeriodicCoerciveHamiltonian_half_sq_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Continuous V) (hVp : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y) := by
  sorry

/-- **Lemma 4.21** (Tran, `lem: flat part H bar`, `chapter-periodic.tex`, statement lines
1207–1211, proof lines 1214–1234): for `H(y, p) = ½|p|² − V(y)` with `V` continuous, periodic and
`min V = 0` (here: `0 ≤ V` and `V y₀ = 0` for some `y₀`), `H̄(0) = 0` and `H̄(p) ≥ 0` for every `p`,
so `min H̄ = 0`, attained at `0`. The proof is the book's: `H̄(0) ≤ 0` from `φ = 0`, and
`H̄(p) ≥ -V(y)` at almost every `y` by Corollary 4.15, hence at points arbitrarily close to `y₀`.
(The book picks differentiability points `y_k → y₀`; an almost-everywhere statement is used
directly.) -/
theorem effectiveHamiltonian_half_sq_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0) :
    effectiveHamiltonian hH 0 = 0 ∧ ∀ p, 0 ≤ effectiveHamiltonian hH p := by
  sorry

end PDEBase.HamiltonJacobi

end
