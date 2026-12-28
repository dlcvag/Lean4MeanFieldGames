/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.Family
import PDEBase.HamiltonJacobi.HomogenizationRate.Basic
import PDEBase.HamiltonJacobi.EffectiveHamiltonian

/-!
# Correctors with a Lipschitz selection form a corrector family

If the cell problems have a selection `v(y, p)` Lipschitz in `p` (Tran, condition
`eq:Lipschitz selection of cell problems`, `chapter-periodic.tex`, lines 2607–2613), then `v` is a
corrector family on every ball `‖p‖ ≤ R`, with error `0`, `p`-Lipschitz constant `L`, and
constants `Lξ` and `B` that depend on `R` only. The `ξ`-Lipschitz bound is the argument of Tran's
Lemma 1.32 with an explicit constant, and the bound of `v` comes from periodicity.

## Main declarations

* `PDEBase.HamiltonJacobi.exists_selection_corrector_family`
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A continuous periodic function is bounded. -/
private lemma exists_abs_bound_periodic {n : ℕ} {f : Eu n → ℝ} (hc : Continuous f)
    (hp : IsPeriodic f) : ∃ M : ℝ, ∀ y, |f y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_cellCube n).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun y => ?_⟩
  obtain ⟨k, hk⟩ := exists_cellCube_shift y
  have e : f y = f (y - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
    have := hp k (y - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rwa [sub_add_cancel] at this
  rw [e]
  simpa using hM _ hk

/-- A cell solution is Lipschitz with a constant that depends only on a bound for `H̄(p)`. -/
private lemma lipschitz_cell_solution {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {Bc R R' : ℝ}
    (hR : ∀ y p : Eu n, R' ≤ ‖p‖ → Bc + 1 ≤ H y p) {p : Eu n} (hp : ‖p‖ ≤ R)
    (hcB : effectiveHamiltonian hH p ≤ Bc) {v : Eu n → ℝ} (hv : Continuous v)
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

/-- **The selection is a corrector family**: for every `R` there are `G, B ≥ 0` with
`v` a corrector family on `‖p‖ ≤ R` with error `0`, `ξ`-Lipschitz constant `G`, `p`-Lipschitz
constant `max L 0` and bound `B`. -/
theorem exists_selection_corrector_family {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {v : Eu n → Eu n → ℝ} {L : ℝ}
    (hv_cont : ∀ p, Continuous (fun y => v y p)) (hv_per : ∀ p, IsPeriodic (fun y => v y p))
    (hv_cell : ∀ p, IsCellSolution H p (effectiveHamiltonian hH p) (fun y => v y p))
    (hv_lip : ∀ y p q, |v y p - v y q| ≤ L * ‖p - q‖) (R : ℝ) :
    ∃ G B : ℝ, 0 ≤ G ∧ 0 ≤ B ∧
      IsCorrectorFamily H (effectiveHamiltonian hH) R 0 G (max L 0) B v := by
  obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : Eu n) R).exists_bound_of_continuousOn
    hH.continuous_effectiveHamiltonian.continuousOn
  obtain ⟨R', hR'⟩ := hH.coercive (Mc + 1)
  obtain ⟨B0, hB0⟩ := exists_abs_bound_periodic (hv_cont 0) (hv_per 0)
  have hcB : ∀ p : Eu n, ‖p‖ ≤ R → effectiveHamiltonian hH p ≤ Mc := fun p hp => by
    have := hMc p (by simpa using hp)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hlipξ : ∀ p : Eu n, ‖p‖ ≤ R → LipschitzWith (R' + R).toNNReal (fun y => v y p) :=
    fun p hp => lipschitz_cell_solution hH hR' hp (hcB p hp) (hv_cont p) (hv_cell p)
  have hLn : ∀ y p q, |v y p - v y q| ≤ max L 0 * ‖p - q‖ := fun y p q =>
    (hv_lip y p q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨((R' + R).toNNReal : ℝ), max B0 0 + max L 0 * |R|, NNReal.coe_nonneg _, by positivity, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ ξ' p p' hp hp'
    have h1 := (hlipξ p hp).dist_le_mul ξ ξ'
    rw [Real.dist_eq, dist_eq_norm] at h1
    have h2 := hLn ξ' p p'
    have h3 : |v ξ p - v ξ' p'| ≤ |v ξ p - v ξ' p| + |v ξ' p - v ξ' p'| := by
      have := abs_add_le (v ξ p - v ξ' p) (v ξ' p - v ξ' p')
      rwa [sub_add_sub_cancel] at this
    linarith
  · intro ξ p hp
    have h1 := hLn ξ p 0
    have h2 := hB0 ξ
    have h3 : ‖p - 0‖ ≤ |R| := by rw [sub_zero]; exact hp.trans (le_abs_self _)
    have h4 : |v ξ p| ≤ |v ξ 0| + |v ξ p - v ξ 0| := by
      have := abs_add_le (v ξ 0) (v ξ p - v ξ 0)
      rwa [add_sub_cancel] at this
    have h5 := mul_le_mul_of_nonneg_left h3 (le_max_right L 0)
    have := le_max_left B0 0
    linarith
  · intro ξ p q hp hq
    have := (hv_cell p).2.nonneg trivial hq
    linarith
  · intro ξ p q hp hq
    have := (hv_cell p).1.le_zero trivial hq
    linarith

end PDEBase.HamiltonJacobi

end
