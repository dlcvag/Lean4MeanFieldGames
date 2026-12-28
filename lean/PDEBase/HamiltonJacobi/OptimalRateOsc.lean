/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.HomogenizationRate.Selection

/-!
# Uniform oscillation of periodic cell solutions

For `p` in a ball, every continuous periodic cell solution at `p` is Lipschitz with a constant
that depends only on the ball and on the coercivity of `H`, hence has oscillation bounded by a
constant independent of `p` and of the solution.

## Main declarations

* `PDEBase.HamiltonJacobi.cell_solution_oscillation_bound`
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

namespace PDEBase.HamiltonJacobi

private abbrev EuO (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A cell solution is Lipschitz with a constant that depends only on a bound for `H̄(p)`. -/
private lemma lipschitz_cell_solution_osc {n : ℕ} {H : EuO n → EuO n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {Bc R R' : ℝ}
    (hR : ∀ y p : EuO n, R' ≤ ‖p‖ → Bc + 1 ≤ H y p) {p : EuO n} (hp : ‖p‖ ≤ R)
    (hcB : effectiveHamiltonian hH p ≤ Bc) {v : EuO n → ℝ} (hv : Continuous v)
    (hs : IsCellSolution H p (effectiveHamiltonian hH p) v) :
    LipschitzWith (R' + R).toNNReal v := by
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
    hv fun y q hq => ?_
  have h1 : H y (p + q) - effectiveHamiltonian hH p ≤ 0 := hs.1.le_zero trivial hq
  have h2 : ‖p + q‖ < R' := by
    by_contra hnot
    have := hR y (p + q) (not_lt.mp hnot)
    linarith
  have h3 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
    have := norm_sub_le (p + q) p
    simpa using this
  exact h3.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R' + R).trans (Real.le_coe_toNNReal _))

/-- **Uniform oscillation of cell solutions**: for `‖p‖ ≤ R`, every continuous periodic cell
solution at `p` has oscillation at most `M`, with `M` depending only on `H` and `R`. -/
theorem cell_solution_oscillation_bound {n : ℕ} {H : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ R →
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v → IsPeriodic v →
        IsCellSolution H p (effectiveHamiltonian hH p) v → ∀ y z, |v y - v z| ≤ M := by
  obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : EuO n) R).exists_bound_of_continuousOn
    hH.continuous_effectiveHamiltonian.continuousOn
  obtain ⟨R', hR'⟩ := hH.coercive (Mc + 1)
  obtain ⟨D, hD⟩ := (isCompact_cellCube n).isBounded.exists_norm_le
  have hD0 : 0 ≤ max D 0 := le_max_right _ _
  refine ⟨((R' + R).toNNReal : ℝ) * (2 * max D 0), by positivity, ?_⟩
  intro p hp v hv hper hs y z
  have hcB : effectiveHamiltonian hH p ≤ Mc := by
    have := hMc p (by simpa using hp)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hlip := lipschitz_cell_solution_osc hH hR' hp hcB hv hs
  obtain ⟨k, hk⟩ := exists_cellCube_shift y
  obtain ⟨l, hl⟩ := exists_cellCube_shift z
  have ey : v y = v (y - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
    have := hper k (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rwa [sub_add_cancel] at this
  have ez : v z = v (z - WithLp.toLp 2 (fun i => (l i : ℝ))) := by
    have := hper l (z - WithLp.toLp 2 (fun i => (l i : ℝ)))
    rwa [sub_add_cancel] at this
  have h1 := hlip.dist_le_mul (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
    (z - WithLp.toLp 2 (fun i => (l i : ℝ)))
  rw [Real.dist_eq, dist_eq_norm, ← ey, ← ez] at h1
  have h2 : ‖(y - WithLp.toLp 2 (fun i => (k i : ℝ))) -
      (z - WithLp.toLp 2 (fun i => (l i : ℝ)))‖ ≤ 2 * max D 0 := by
    have a := hD _ hk
    have b := hD _ hl
    have := norm_sub_le (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
      (z - WithLp.toLp 2 (fun i => (l i : ℝ)))
    have := le_max_left D 0
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _))

end PDEBase.HamiltonJacobi
