/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.DiscountedCell

/-!
# Challenge: estimates for the discounted cell problem

Targets from `PDEBase.HamiltonJacobi.DiscountedCellEstimates`, for Section 4.7 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: Lemma 4.38 and the discounted cell solution
`v^λ(y, p)` (`chapter-periodic.tex`, lines 2431–2488). Each statement is the proved one, with
`sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Lemma 4.38 (i), Lipschitz dependence on `p`** (Tran, `lem: estimates for discount E-p`,
`chapter-periodic.tex`, statement lines 2443–2447, proof lines 2459–2466): if `H(y, ·)` is
`C`-Lipschitz for every `y`, then for `λ > 0` and any bounded continuous viscosity solutions
`wp, wq` of `λ w + H(y, p + Dw) = 0` and `λ w + H(y, q + Dw) = 0`, we have
`λ |wp y - wq y| ≤ C ‖p - q‖`. No explicit periodicity assumption is needed because bounded
continuous solutions on `ℝⁿ` are unique (hence periodic). The "in particular" bound
`|H̄(p) - H̄(q)| ≤ C ‖p - q‖` is already `lipschitzWith_effectiveHamiltonian`. -/
theorem IsPeriodicCoerciveHamiltonian.discounted_lipschitz_in_p {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    {lam : ℝ} (hlam : 0 < lam) {p q : EuclideanSpace ℝ (Fin n)}
    {wp wq : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwp_cont : Continuous wp) (hwp_bdd : Bornology.IsBounded (Set.range wp))
    (hwp : IsStaticViscositySolution Set.univ (fun y r q' => lam * r + H y (p + q')) wp)
    (hwq_cont : Continuous wq) (hwq_bdd : Bornology.IsBounded (Set.range wq))
    (hwq : IsStaticViscositySolution Set.univ (fun y r q' => lam * r + H y (q + q')) wq)
    (y : EuclideanSpace ℝ (Fin n)) :
    lam * |wp y - wq y| ≤ C * ‖p - q‖ := by
  sorry

/-- **Lemma 4.38 (ii), rate of the discounted approximation uniformly on balls** (Tran,
`lem: estimates for discount E-p`, `chapter-periodic.tex`, statement lines 2448–2452, proof
lines 2468–2487): for every `R`, there is `K ≥ 0` (independent of `p ∈ B̄(0, R)`, `λ > 0`, `w`,
`y`) such that every bounded continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0`
satisfies `|λ w y + H̄(p)| ≤ K λ`. The book states the open ball `B(0, R)`; the closed ball is
slightly stronger by the same proof. In step 4 of the book's proof, the cell solution `v` is
normalized by subtracting `v 0` (`v - v 0`) rather than `min v`, which gives the same uniform
bound. -/
theorem IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ lam : ℝ, 0 < lam → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        Continuous w → Bornology.IsBounded (Set.range w) →
        IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
        ∀ y, |lam * w y + effectiveHamiltonian hH p| ≤ K * lam := by
  sorry

/-- **Uniqueness for the discounted cell problem** (`chapter-periodic.tex`, lines 2431–2434): for
every `p` and `λ > 0`, the discounted equation `λ v + H(y, p + Dv) = 0` has a unique bounded
continuous viscosity solution in `ℝⁿ`. -/
theorem IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v ∧ Bornology.IsBounded (Set.range v) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v := by
  sorry

/-- For `λ > 0`, `discountedCellSolution hH lam p` is continuous (`chapter-periodic.tex`,
line 2434). -/
theorem continuous_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    Continuous (discountedCellSolution hH lam p) := by
  sorry

/-- For `λ > 0`, `discountedCellSolution hH lam p` has bounded range (`chapter-periodic.tex`,
line 2434). -/
theorem isBounded_range_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Set.range (discountedCellSolution hH lam p)) := by
  sorry

/-- For `λ > 0`, `discountedCellSolution hH lam p` is a static viscosity solution of
`λ v + H(y, p + Dv) = 0` (`chapter-periodic.tex`, lines 2431–2434). -/
theorem isStaticViscositySolution_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q))
      (discountedCellSolution hH lam p) := by
  sorry

/-- Every bounded continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0` (`λ > 0`) equals
`discountedCellSolution hH lam p` (`chapter-periodic.tex`, line 2434). -/
theorem eq_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cont : Continuous w) (hw_bdd : Bornology.IsBounded (Set.range w))
    (hw : IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w) :
    w = discountedCellSolution hH lam p := by
  sorry

/-- For `λ > 0`, `discountedCellSolution hH lam p` is `ℤⁿ`-periodic (`chapter-periodic.tex`,
lines 2431–2434). -/
theorem isPeriodic_discountedCellSolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) :
    IsPeriodic (discountedCellSolution hH lam p) := by
  sorry

/-- **Lemma 4.38 (i)** specialized to `discountedCellSolution` (Tran,
`lem: estimates for discount E-p`, `chapter-periodic.tex`, lines 2443–2447). -/
theorem discountedCellSolution_lipschitz_in_p {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    {lam : ℝ} (hlam : 0 < lam) (p q y : EuclideanSpace ℝ (Fin n)) :
    lam * |discountedCellSolution hH lam p y - discountedCellSolution hH lam q y| ≤
      C * ‖p - q‖ := by
  sorry

/-- **Lemma 4.38 (ii)** specialized to `discountedCellSolution` (Tran,
`lem: estimates for discount E-p`, `chapter-periodic.tex`, lines 2448–2452). -/
theorem exists_discountedCellSolution_rate_uniform {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y))
    (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ lam : ℝ, 0 < lam → ∀ y : EuclideanSpace ℝ (Fin n),
        |lam * discountedCellSolution hH lam p y + effectiveHamiltonian hH p| ≤ K * lam := by
  sorry

end PDEBase.HamiltonJacobi

end
