/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.MetricSubsolutions
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Facts about the Lagrangian `L` of a Hamiltonian satisfying `con:H-maximal-sub-superlinear`

Tools for Theorems 2.47 and 2.48 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter2-HJ.tex`, lines 1704–1840).

## Main declarations

* `PDEBase.HamiltonJacobi.inner_le_lagrangianOfHamiltonian_add`: the Fenchel inequality
  `⟪q, v⟫ ≤ L(x, v) + H(x, q)`.
* `PDEBase.HamiltonJacobi.hamiltonian_le_of_inner_le`: if `⟪p, v⟫ ≤ L(x, v) + μ` for every `v`,
  then `H(x, p) ≤ μ`.
* `PDEBase.HamiltonJacobi.continuous_lagrangianOfHamiltonian`: `L` is continuous.
* `PDEBase.HamiltonJacobi.isCoerciveStaticHamiltonian_of_superlinear`: such an `H` is coercive in
  the sense of `IsCoerciveStaticHamiltonian`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **The Fenchel inequality** `⟪q, v⟫ ≤ L(x, v) + H(x, q)` for `H` bounded on balls, convex and
uniformly superlinear. -/
theorem inner_le_lagrangianOfHamiltonian_add {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (x q v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ q v ≤ lagrangianOfHamiltonian H x v + H x q := by
  have hsup_x : Superlinear (H x) := superlinear_of_uniform hH_sup x
  rw [lagrangianOfHamiltonian_eq_iSup (hH_conv x) hsup_x v]
  obtain ⟨R₁, hR₁⟩ := hH_sup (‖v‖ + 1)
  let R : ℝ := max R₁ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  obtain ⟨M₁, hM₁⟩ := hH_bdd R hR_pos
  have hbdd : BddAbove (Set.range fun q' : E n => inner ℝ q' v - H x q') := by
    refine ⟨max 0 (R * ‖v‖ + M₁), ?_⟩
    rintro _ ⟨q', rfl⟩
    by_cases hq' : R ≤ ‖q'‖
    · have h1 : R₁ ≤ ‖q'‖ := (le_max_left R₁ 1).trans hq'
      have h2 : (‖v‖ + 1) * ‖q'‖ ≤ H x q' := hR₁ x q' h1
      have h3 : inner ℝ q' v ≤ ‖q'‖ * ‖v‖ := real_inner_le_norm q' v
      have hnn : 0 ≤ ‖q'‖ := norm_nonneg q'
      exact le_trans (by nlinarith) (le_max_left 0 _)
    · have hlt : ‖q'‖ < R := not_le.mp hq'
      have h1 : |H x q'| ≤ M₁ := hM₁ x q' hlt
      have h2 : -H x q' ≤ M₁ := by linarith [(abs_le.mp h1).1]
      have h3 : inner ℝ q' v ≤ ‖q'‖ * ‖v‖ := real_inner_le_norm q' v
      have h4 : ‖q'‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v)
      exact le_trans (by linarith) (le_max_right 0 _)
  have hle : inner ℝ q v - H x q ≤ ⨆ q' : E n, (inner ℝ q' v - H x q') :=
    le_ciSup hbdd q
  linarith

/-- If `⟪p, v⟫ ≤ L(x, v) + μ` for every `v`, then `H(x, p) ≤ μ` (biconjugation, Tran,
Theorem 2.16). -/
theorem hamiltonian_le_of_inner_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    {x p : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (h : ∀ v, inner ℝ p v ≤ lagrangianOfHamiltonian H x v + μ) : H x p ≤ μ := by
  have hsup_x : Superlinear (H x) := superlinear_of_uniform hH_sup x
  have hbi := lagrangianOfHamiltonian_biconjugate (hH_conv x) hsup_x p
  rw [← hbi, lagrangianOfHamiltonian_eq_iSup (convexOn_lagrangianOfHamiltonian (hH_conv x) hsup_x)
    (superlinear_lagrangianOfHamiltonian (hH_conv x) hsup_x) p]
  refine ciSup_le fun v => ?_
  have := h v
  rw [real_inner_comm] at this
  linarith

/-- The Lagrangian `L` of `H` is continuous on `ℝⁿ × ℝⁿ`. -/
theorem continuous_lagrangianOfHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q) :
    Continuous (Function.uncurry (lagrangianOfHamiltonian H)) :=
  continuous_of_uniformContinuousOn_balls fun R hR =>
    lagrangianOfHamiltonian_uniformContinuousOn_ball hH_bdd hH_uc hH_conv hH_sup hR

/-- A Hamiltonian bounded and uniformly continuous on `ℝⁿ × B(0, R)` and uniformly superlinear is
coercive in the sense of `IsCoerciveStaticHamiltonian`. -/
theorem isCoerciveStaticHamiltonian_of_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q) :
    IsCoerciveStaticHamiltonian H := by
  refine ⟨fun R hR => ?_, hH_uc, ?_⟩
  · obtain ⟨M, hM⟩ := hH_bdd R hR
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M)).subset ?_
    rintro _ ⟨⟨x, q⟩, ⟨-, hq⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hM x q (by simpa using hq)
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨R, hR⟩ := hH_sup (max b 0 + 1)
    have : ∀ᶠ p : E n in Bornology.cobounded (E n), max R 1 ≤ ‖p‖ := by
      have := tendsto_norm_cobounded_atTop (E := E n)
      exact this.eventually (eventually_ge_atTop _)
    filter_upwards [this] with p hp
    have h1 : R ≤ ‖p‖ := (le_max_left R 1).trans hp
    have h2 : 1 ≤ ‖p‖ := (le_max_right R 1).trans hp
    refine le_ciInf fun x => ?_
    have := hR x p h1
    nlinarith [le_max_left b 0, le_max_right b 0]

end PDEBase.HamiltonJacobi

end
