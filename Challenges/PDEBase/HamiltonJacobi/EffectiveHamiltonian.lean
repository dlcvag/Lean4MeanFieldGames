/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: first properties of the effective Hamiltonian

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonian`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **The rate of the discounted approximation** (Tran, `rate of convergence in cell problem`,
`chapter-periodic.tex`, lines 376–382): for every `p` there is `C ≥ 0` such that for every
`λ > 0`, every bounded continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0` satisfies
`|λ w(y) + H̄(p)| ≤ C λ` for all `y`. The book writes `v^λ` for the (unique, periodic) such
solution and asks for the bound in `L^∞(𝕋ⁿ)`; since a bounded continuous solution is unique, the
statement for every bounded continuous solution is the same. -/
theorem IsPeriodicCoerciveHamiltonian.exists_discounted_rate {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous w → Bornology.IsBounded (Set.range w) →
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
      ∀ y, |lam * w y + effectiveHamiltonian hH p| ≤ C * lam := by
  sorry

/-- **Corollary 4.6** (Tran, `coro: rate E-p`, `chapter-periodic.tex`, lines 414–423): for every
`p` there is `C ≥ 0` such that for every `λ > 0` and every bounded continuous solution `w` of
`λ w + H(y, p + Dw) = 0`, the function `u(x) = λ w(x/λ)` is a viscosity solution of
`u + H(x/λ, p + Du) = 0` in `ℝⁿ` and `|u(x) + H̄(p)| ≤ C λ` for all `x`. In Lean `x/λ` is
`λ⁻¹ • x`. The book's `u^λ` is the case where `w = v^λ` is the periodic solution. -/
theorem IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous w → Bornology.IsBounded (Set.range w) →
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
      IsStaticViscositySolution Set.univ (fun x r q => r + H (lam⁻¹ • x) (p + q))
        (fun x => lam * w (lam⁻¹ • x)) ∧
      ∀ x, |lam * w (lam⁻¹ • x) + effectiveHamiltonian hH p| ≤ C * lam := by
  sorry

/-- **The rough bounds for `H̄`** (Tran, `eq: rough bounds for H bar`, `chapter-periodic.tex`,
lines 682–684, from part (a) of the proof of Theorem 4.9): `min_y H(y, p) ≤ H̄(p) ≤ max_y H(y, p)`.
The extrema over the torus are written as `⨅` and `⨆` over `ℝⁿ`, which is the same by
periodicity; the range of `y ↦ H(y, p)` is bounded, so these are the true infimum and supremum. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    (⨅ y, H y p) ≤ effectiveHamiltonian hH p ∧ effectiveHamiltonian hH p ≤ ⨆ y, H y p := by
  sorry

/-- **Coercivity of `H̄`** (Tran, Theorem 4.9, `coninuity & coercivity`, `chapter-periodic.tex`,
statement lines 656–661, part (a) of the proof, lines 668–680): `H̄(p) → +∞` as `‖p‖ → ∞`, in the
form: for every `M` there is `R` with `M ≤ H̄(p)` whenever `R ≤ ‖p‖`. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ effectiveHamiltonian hH p := by
  sorry

/-- **Theorem 4.9, the Lipschitz bound** (Tran, `coninuity & coercivity`, `chapter-periodic.tex`,
statement lines 656–661, part (c) of the proof, lines 708–729): if `p ↦ H(y, p)` is
`C`-Lipschitz for every `y`, then `H̄` is `C`-Lipschitz. -/
theorem IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y)) :
    LipschitzWith C (effectiveHamiltonian hH) := by
  sorry

/-- **Corollary 4.10** (Tran, `cor: H bar locally Lip`, `chapter-periodic.tex`, lines 734–738):
if `p ↦ H(y, p)` is Lipschitz on each ball, with a constant independent of `y`, then `H̄` is
Lipschitz on each ball. -/
theorem IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hLip : ∀ R : ℝ, ∃ L : ℝ≥0, ∀ y, LipschitzOnWith L (H y)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :
    ∀ ρ : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L (effectiveHamiltonian hH)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
  sorry

/-- **Theorem 4.9, continuity** (Tran, `coninuity & coercivity`, `chapter-periodic.tex`,
statement lines 656–661, part (b) of the proof, lines 688–706): `H̄` is continuous. -/
theorem IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) : Continuous (effectiveHamiltonian hH) := by
  sorry

end PDEBase.HamiltonJacobi

end
