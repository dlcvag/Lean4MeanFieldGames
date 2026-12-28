/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscosity
import AnalysisBase.Convex.SupergradientOperations

/-!
# Distance to the Boundary as a Viscosity Solution of the Eikonal Equation

This file formalizes Exercise 8 (`Exercise Eikonal`, `chapter1-HJ.tex`, lines 601–611) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

For an open set `U ⊆ ℝⁿ` with nonempty boundary `frontier U` (in particular, any bounded open
nonempty set `U ⊆ ℝⁿ` with `n > 0`), the distance function `u(x) = Metric.infDist x (frontier U)`
is globally `1`-Lipschitz, vanishes on `frontier U`, and is a static viscosity solution of the
eikonal equation `‖Du‖ - 1 = 0` in `U`. No smoothness of `frontier U` is needed.

## Proof outline

* **`1`-Lipschitz and boundary values:** `Metric.lipschitzWith_infDist_pt` and
  `Metric.infDist_zero_of_mem`.
* **Viscosity subsolution (`‖p‖ ≤ 1` for `p ∈ D⁺u(x)`):** Test the Fréchet superdifferential
  inequality along `h = (-t) • p` for small `t > 0` using `1`-Lipschitzness of `u`.
* **Viscosity supersolution (`1 ≤ ‖p‖` for `p ∈ D⁻u(x)`):** Since `frontier U` is closed and
  nonempty in the proper space `ℝⁿ`, `IsClosed.exists_infDist_eq_dist` yields `y ∈ frontier U`
  with `u x = dist x y > 0`. Along `x + t • (y - x)` (`t ∈ (0, 1]`),
  `u (x + t • (y - x)) ≤ dist (x + t • (y - x)) y = (1 - t) * u x`. Testing `p ∈ D⁻u(x)` along
  `h = t • (y - x)` and applying Cauchy–Schwarz yields `1 ≤ ‖p‖`.

## Main declarations

* `PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal`
* `PDEBase.HamiltonJacobi.infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (norm_le_of_isSupergradient_lipschitz)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Exercise 8 (distance to the boundary solves the eikonal equation)** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `Exercise Eikonal`, `chapter1-HJ.tex`, lines 601–611):

For any open set `U ⊆ ℝⁿ` with nonempty boundary `frontier U`, `u x = Metric.infDist x (frontier U)`
is globally `1`-Lipschitz, vanishes on `frontier U`, and is a static viscosity solution of
`‖Du‖ - 1 = 0` in `U`. -/
theorem infDist_frontier_isStaticViscositySolution_eikonal {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hfr_ne : (frontier U).Nonempty) :
    LipschitzWith 1 (fun x => Metric.infDist x (frontier U)) ∧
      (∀ x ∈ frontier U, Metric.infDist x (frontier U) = 0) ∧
      IsStaticViscositySolution U (fun _ _ p => ‖p‖ - 1)
        (fun x => Metric.infDist x (frontier U)) := by
  let u : E n → ℝ := fun x => Metric.infDist x (frontier U)
  have hu_lip : LipschitzWith 1 u := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have h1 := Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := frontier U)
    have h2 := Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := frontier U)
    rw [dist_comm b a] at h2
    dsimp only [u]
    constructor <;> linarith
  have hu_zero : ∀ x ∈ frontier U, u x = 0 := fun x hx => Metric.infDist_zero_of_mem hx
  rw [isStaticViscositySolution_iff_of_isOpen hU_open]
  refine ⟨hu_lip, hu_zero, ?_, ?_⟩
  · -- Subsolution: ‖p‖ - 1 ≤ 0 for all p ∈ D⁺u(x)
    intro x _ p hp
    have hle := norm_le_of_isSupergradient_lipschitz hu_lip hp
    rw [NNReal.coe_one] at hle
    linarith
  · -- Supersolution: 0 ≤ ‖p‖ - 1 for all p ∈ D⁻u(x)
    intro x hx p hp
    obtain ⟨y, hy_fr, hdist_eq⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
    have hy_ne : y ≠ x := by
      intro heq
      rw [heq] at hy_fr
      exact hy_fr.2 (hU_open.interior_eq.symm ▸ hx)
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hy_ne
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne
    have hux_eq : u x = ‖y - x‖ := by
      dsimp only [u]
      rw [hdist_eq, dist_comm, dist_eq_norm]
    have hge : 1 ≤ ‖p‖ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hp ε hε)
      let t : ℝ := min 1 (δ / (2 * ‖y - x‖))
      have ht_pos : 0 < t := lt_min one_pos (by positivity)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have hmem : dist (t • (y - x)) (0 : E n) < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have h1 : t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
        have h2 : (δ / (2 * ‖y - x‖)) * ‖y - x‖ = δ / 2 := by field_simp [hnorm_pos.ne']
        linarith
      have hineq := hδ hmem
      have hu_xt : u (x + t • (y - x)) ≤ (1 - t) * ‖y - x‖ := by
        have hle_y : u (x + t • (y - x)) ≤ dist (x + t • (y - x)) y :=
          Metric.infDist_le_dist_of_mem hy_fr
        have hdist_xt : dist (x + t • (y - x)) y = (1 - t) * ‖y - x‖ := by
          rw [dist_comm, dist_eq_norm]
          have heq : y - (x + t • (y - x)) = (1 - t) • (y - x) := by module
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le_one)]
        linarith
      have hnorm_h : ‖t • (y - x)‖ = t * ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      change u x + inner ℝ p (t • (y - x)) - ε * ‖t • (y - x)‖ ≤ u (x + t • (y - x)) at hineq
      rw [hux_eq, hnorm_h, inner_smul_right] at hineq
      have hcs : -inner ℝ p (y - x) ≤ ‖p‖ * ‖y - x‖ := by
        have h1 : inner ℝ p (-(y - x)) ≤ ‖p‖ * ‖-(y - x)‖ := real_inner_le_norm p (-(y - x))
        rw [inner_neg_right, norm_neg] at h1
        exact h1
      have hmul : t * ‖y - x‖ * 1 ≤ t * ‖y - x‖ * (‖p‖ + ε) := by
        have h1 : t * (‖y - x‖ - ε * ‖y - x‖) ≤ t * (-inner ℝ p (y - x)) := by linarith
        have h2 : t * (-inner ℝ p (y - x)) ≤ t * (‖p‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left hcs ht_pos.le
        nlinarith
      exact le_of_mul_le_mul_left hmul (mul_pos ht_pos hnorm_pos)
    linarith

/-- **Exercise 8 (bounded open nonempty domain in `ℝⁿ`, `n > 0`)** (Tran, `Exercise Eikonal`,
`chapter1-HJ.tex`, lines 601–611):

For `n > 0` and any bounded open nonempty set `U ⊆ ℝⁿ`, `frontier U` is nonempty and
`u(x) = Metric.infDist x (frontier U)` is `1`-Lipschitz, vanishes on `frontier U`, and is a
static viscosity solution of `‖Du‖ - 1 = 0` in `U`. -/
theorem infDist_frontier_isStaticViscositySolution_eikonal_of_isBounded {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) :
    LipschitzWith 1 (fun x => Metric.infDist x (frontier U)) ∧
      (∀ x ∈ frontier U, Metric.infDist x (frontier U) = 0) ∧
      IsStaticViscositySolution U (fun _ _ p => ‖p‖ - 1)
        (fun x => Metric.infDist x (frontier U)) := by
  have hUc_ne : Uᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : E n)
    let x : E n := EuclideanSpace.single ⟨0, hn⟩ (max R 0 + 1)
    refine ⟨x, fun hxU => ?_⟩
    have hx_cb := hR hxU
    rw [mem_closedBall_zero_iff] at hx_cb
    have hx_norm : ‖x‖ = max R 0 + 1 := by
      simp [x, EuclideanSpace.single, abs_of_pos (by positivity : 0 < max R 0 + 1)]
    have : max R 0 + 1 ≤ R := hx_norm ▸ hx_cb
    linarith [le_max_left R 0]
  have hfr_ne : (frontier U).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
    have hclopen : IsClopen U := by
      refine ⟨?_, hU_open⟩
      rw [← frontier_subset_iff_isClosed, hfr_empty]
      exact empty_subset U
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact hU_ne.ne_empty rfl
    · simp at hUc_ne
  exact infDist_frontier_isStaticViscositySolution_eikonal hU_open hfr_ne

end PDEBase.HamiltonJacobi
