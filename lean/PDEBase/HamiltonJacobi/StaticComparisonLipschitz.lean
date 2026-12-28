/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetTouching
import PDEBase.HamiltonJacobi.DoublingDerivatives
import PDEBase.HamiltonJacobi.StaticViscosity

/-!
# Comparison Principle and Uniqueness for the Static Equation with a Lipschitz Function

This file formalizes item 3 of Remark 1.21 (`rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, modifying Theorem 1.18
(`PDEBase.HamiltonJacobi.StaticComparison`):

When `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0` (with no growth or Lipschitz
assumption for large `p`, matching the `uc_ball` field of `IsCoerciveStaticHamiltonian`), if `u`
is a bounded continuous static viscosity subsolution and `v` is a bounded continuous static
viscosity supersolution of `u + H(x, Du) = 0` on `ℝⁿ`, and at least one of `u`, `v` is globally
Lipschitz, then `u ≤ v`. Consequently, two bounded continuous solutions, one of which is
Lipschitz, are equal.

## Proof outline

1. **`v` Lipschitz (`staticViscosity_comparison_of_lipschitz_right`):** Follow the doubling of
   variables of Theorem 1.18 (`StaticComparison.lean`) with
   `Φ(x, y) = u(x) - v(y) - ‖x - y‖² / ε² - ε (‖x‖² + ‖y‖²)`. From `Φ(xε, yε) ≥ Φ(xε, xε)` and
   `LipschitzWith L v`, we obtain `‖xε - yε‖² / ε² ≤ (L + 4 √M √ε) ‖xε - yε‖`, hence
   `‖xε - yε‖ / ε² ≤ L + 1` for small `ε`. The test momenta `pε = (2 / ε²)(xε - yε) + 2 ε xε`
   and `qε = (2 / ε²)(xε - yε) - 2 ε yε` therefore lie in the fixed ball `B(0, 2 L + 4)` with
   `dist (yε, qε) (xε, pε) → 0`, and uniform continuity of `H` on `ℝⁿ × B(0, 2 L + 4)` yields a
   contradiction.
2. **`u` Lipschitz (`staticViscosity_comparison_of_lipschitz_left`):** Follows from the
   `v`-Lipschitz case by the exact negation symmetry
   `(u', v', H') = (-v, -u, fun x p => -H x (-p))`.
3. **Uniqueness (`staticViscosity_unique_of_lipschitz`):** Combine both comparison theorems.

## Main declarations

* `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_lipschitz_right`
* `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_lipschitz_left`
* `PDEBase.HamiltonJacobi.staticViscosity_unique_of_lipschitz`
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Remark 1.21, item 3: Comparison with a Lipschitz supersolution -/

/-- **Remark 1.21, item 3 (`v` Lipschitz)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

If `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, `u` is a bounded continuous
static viscosity subsolution of `u + H(x, Du) = 0` on `ℝⁿ`, and `v` is a bounded `L`-Lipschitz
static viscosity supersolution of `u + H(x, Du) = 0` on `ℝⁿ`, then `u x ≤ v x` for all `x`. -/
theorem staticViscosity_comparison_of_lipschitz_right {n : ℕ} {L : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_cont : Continuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_lip : LipschitzWith L v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁_lt⟩ := hnot
  let σ : ℝ := u x₁ - v x₁
  have hσ_pos : 0 < σ := sub_pos.mpr hx₁_lt
  -- Common uniform bound M > 0 for |u| and |v|
  obtain ⟨Mu, hMu⟩ := hu_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨Mv, hMv⟩ := hv_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM_pos, hu_le_M, hv_le_M⟩ :
      ∃ M : ℝ, 0 < M ∧ (∀ x, |u x| ≤ M) ∧ (∀ x, |v x| ≤ M) := by
    refine ⟨max (max Mu Mv) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x => ?_, fun x => ?_⟩
    · have hx : u x ∈ closedBall (0 : ℝ) Mu := hMu ⟨x, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      exact hx.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hx : v x ∈ closedBall (0 : ℝ) Mv := hMv ⟨x, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      exact hx.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨sM, hsM_pos, hsM_sq⟩ : ∃ sM : ℝ, 0 < sM ∧ sM ^ 2 = M :=
    ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, Real.sq_sqrt hM_pos.le⟩
  -- Fixed momentum radius R_ball = 2 * L + 4 and uniform continuity modulus δ_H of H on B(0, R_ball)
  let R_ball : ℝ := 2 * (L : ℝ) + 4
  have hR_ball_pos : 0 < R_ball := by dsimp [R_ball]; positivity
  obtain ⟨δ_H, hδ_H_pos, hδ_H⟩ :=
    Metric.uniformContinuousOn_iff.mp (hH_uc R_ball hR_ball_pos) (σ / 2) (half_pos hσ_pos)
  -- Choose ε > 0 small enough for all bounds simultaneously
  obtain ⟨ε, hε_pos, hε_le_1, hε_le_2, hε_le_3, hε_le_4⟩ :
      ∃ ε : ℝ, 0 < ε ∧
        ε ≤ σ / (4 * (1 + ‖x₁‖ ^ 2)) ∧
        ε ≤ (1 / (4 * sM + 1)) ^ 2 ∧
        ε ≤ δ_H / (2 * sM + 1) ∧
        ε ≤ (δ_H / (8 * sM + 1)) ^ 2 := by
    refine ⟨min (σ / (4 * (1 + ‖x₁‖ ^ 2)))
      (min ((1 / (4 * sM + 1)) ^ 2)
        (min (δ_H / (2 * sM + 1)) ((δ_H / (8 * sM + 1)) ^ 2))), ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Auxiliary doubled function Φ(x, y)
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => u p.1 - v p.2 - ‖p.1 - p.2‖ ^ 2 / ε ^ 2 - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
  have hΦ_cont : Continuous Φ := by
    refine (((hu_cont.comp continuous_fst).sub
      (hv_lip.continuous.comp continuous_snd)).sub
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const (ε ^ 2))).sub
      (continuous_const.mul
        ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)))
  -- Global maximum of Φ is attained on a compact product of closed balls
  let R : ℝ := Real.sqrt ((4 * M + 1) / ε) + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have h00_K : ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) ∈ K :=
    ⟨mem_closedBall_self hR_pos.le, mem_closedBall_self hR_pos.le⟩
  obtain ⟨⟨xε, yε⟩, _, hxy_max_K⟩ := hK_comp.exists_isMaxOn ⟨(0, 0), h00_K⟩ hΦ_cont.continuousOn
  have hxy_max : ∀ x y, Φ (x, y) ≤ Φ (xε, yε) := by
    intro x y
    by_cases hmem : (x, y) ∈ K
    · exact hxy_max_K hmem
    · have h00_le : Φ (0, 0) ≤ Φ (xε, yε) := hxy_max_K h00_K
      have hge_R : R ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        have hnot_both : ¬ (‖x‖ ≤ R ∧ ‖y‖ ≤ R) := by
          simpa [K, mem_prod, mem_closedBall_zero_iff] using hmem
        by_cases hxR : ‖x‖ ≤ R
        · have hyR : R < ‖y‖ := lt_of_not_ge fun hy => hnot_both ⟨hxR, hy⟩
          have hsq : R ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖x‖]
        · have hxR' : R < ‖x‖ := lt_of_not_ge hxR
          have hsq : R ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖y‖]
      have hR_sq : (4 * M + 1) / ε ≤ R ^ 2 := by
        have hsqrt_le : Real.sqrt ((4 * M + 1) / ε) ≤ R := by dsimp [R]; linarith
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
        rw [Real.mul_self_sqrt (by positivity)] at hsq
        linarith
      have hpen : 4 * M + 1 ≤ ε * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        have h1 : (4 * M + 1) / ε ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := hR_sq.trans hge_R
        have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
        rwa [mul_div_cancel₀ _ hε_pos.ne'] at h2
      have hu_x := (abs_le.mp (hu_le_M x)).2
      have hv_y := (abs_le.mp (hv_le_M y)).1
      have hu_0 := (abs_le.mp (hu_le_M 0)).1
      have hv_0 := (abs_le.mp (hv_le_M 0)).2
      have hΦ_le_00 : Φ (x, y) ≤ Φ (0, 0) := by
        dsimp only [Φ]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, sub_zero, add_zero, mul_zero]
        have hdiv_nn : 0 ≤ ‖x - y‖ ^ 2 / ε ^ 2 := by positivity
        linarith
      exact hΦ_le_00.trans h00_le
  -- Lower bound σ / 2 ≤ u xε - v yε
  have huv_ge : σ / 2 ≤ u xε - v yε := by
    have h1 : Φ (x₁, x₁) ≤ Φ (xε, yε) := hxy_max x₁ x₁
    have h2 : 2 * ε * ‖x₁‖ ^ 2 ≤ σ / 2 := by
      have hε1_mul : ε * (4 * (1 + ‖x₁‖ ^ 2)) ≤ σ := by
        have h := mul_le_mul_of_nonneg_right hε_le_1 (by positivity : 0 ≤ 4 * (1 + ‖x₁‖ ^ 2))
        rwa [div_mul_cancel₀ _ (by positivity : (4 : ℝ) * (1 + ‖x₁‖ ^ 2) ≠ 0)] at h
      nlinarith
    have hnn1 : 0 ≤ ‖xε - yε‖ ^ 2 / ε ^ 2 := by positivity
    have hnn2 : 0 ≤ ε * (‖xε‖ ^ 2 + ‖yε‖ ^ 2) := by positivity
    dsimp only [Φ] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero] at h1
    dsimp only [σ] at h2 ⊢
    linarith
  -- Step 1: bounds from Φ(xε, yε) ≥ Φ(0, 0)
  have hstep1 : ‖xε - yε‖ ^ 2 / ε ^ 2 + ε * (‖xε‖ ^ 2 + ‖yε‖ ^ 2) ≤ 4 * M := by
    have h1 := hxy_max 0 0
    dsimp only [Φ] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, add_zero, mul_zero] at h1
    have := (abs_le.mp (hu_le_M xε)).2
    have := (abs_le.mp (hv_le_M yε)).1
    have := (abs_le.mp (hu_le_M 0)).1
    have := (abs_le.mp (hv_le_M 0)).2
    linarith
  have hdiff_le : ‖xε - yε‖ ≤ 2 * sM * ε := by
    have hsq : ‖xε - yε‖ ^ 2 ≤ (2 * sM * ε) ^ 2 := by
      have h1 : ‖xε - yε‖ ^ 2 / ε ^ 2 ≤ 4 * M := by
        have hnn : 0 ≤ ε * (‖xε‖ ^ 2 + ‖yε‖ ^ 2) := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hε_pos.ne')] at h2
      have h3 : (2 * sM * ε) ^ 2 = 4 * M * ε ^ 2 := by
        calc (2 * sM * ε) ^ 2 = 4 * sM ^ 2 * ε ^ 2 := by ring
        _ = 4 * M * ε ^ 2 := by rw [hsM_sq]
      linarith only [h2, h3]
    nlinarith only [hsq, norm_nonneg (xε - yε),
      mul_nonneg (mul_nonneg two_pos.le hsM_pos.le) hε_pos.le]
  have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hxε_le : ‖xε‖ ≤ 2 * sM / Real.sqrt ε := by
    have hsq : ‖xε‖ ^ 2 ≤ (2 * sM / Real.sqrt ε) ^ 2 := by
      have h1 : ε * ‖xε‖ ^ 2 ≤ 4 * M := by
        have hnn1 : 0 ≤ ‖xε - yε‖ ^ 2 / ε ^ 2 := by positivity
        have hnn2 : 0 ≤ ε * ‖yε‖ ^ 2 := by positivity
        linarith only [hstep1, hnn1, hnn2]
      have h2 : (2 * sM / Real.sqrt ε) ^ 2 = 4 * M / ε := by
        rw [div_pow, hsε_sq]
        have : (2 * sM) ^ 2 = 4 * M := by
          calc (2 * sM) ^ 2 = 4 * sM ^ 2 := by ring
          _ = 4 * M := by rw [hsM_sq]
        rw [this]
      rw [h2, le_div_iff₀ hε_pos]
      linarith only [h1]
    nlinarith only [hsq, norm_nonneg xε, div_nonneg (mul_nonneg two_pos.le hsM_pos.le) hsε_pos.le]
  have hyε_le : ‖yε‖ ≤ 2 * sM / Real.sqrt ε := by
    have hsq : ‖yε‖ ^ 2 ≤ (2 * sM / Real.sqrt ε) ^ 2 := by
      have h1 : ε * ‖yε‖ ^ 2 ≤ 4 * M := by
        have hnn1 : 0 ≤ ‖xε - yε‖ ^ 2 / ε ^ 2 := by positivity
        have hnn2 : 0 ≤ ε * ‖xε‖ ^ 2 := by positivity
        linarith only [hstep1, hnn1, hnn2]
      have h2 : (2 * sM / Real.sqrt ε) ^ 2 = 4 * M / ε := by
        rw [div_pow, hsε_sq]
        have : (2 * sM) ^ 2 = 4 * M := by
          calc (2 * sM) ^ 2 = 4 * sM ^ 2 := by ring
          _ = 4 * M := by rw [hsM_sq]
        rw [this]
      rw [h2, le_div_iff₀ hε_pos]
      linarith only [h1]
    nlinarith only [hsq, norm_nonneg yε, div_nonneg (mul_nonneg two_pos.le hsM_pos.le) hsε_pos.le]
  have h2εx_le : 2 * ε * ‖xε‖ ≤ 4 * sM * Real.sqrt ε := by
    have h1 := mul_le_mul_of_nonneg_left hxε_le (by positivity : 0 ≤ 2 * ε)
    have h2 : 2 * ε * (2 * sM / Real.sqrt ε) = 4 * sM * Real.sqrt ε := by
      calc 2 * ε * (2 * sM / Real.sqrt ε) = 2 * Real.sqrt ε ^ 2 * (2 * sM / Real.sqrt ε) := by
            rw [hsε_sq]
        _ = 4 * sM * Real.sqrt ε := by field_simp [hsε_pos.ne']; ring
    linarith only [h1, h2]
  have h2εy_le : 2 * ε * ‖yε‖ ≤ 4 * sM * Real.sqrt ε := by
    have h1 := mul_le_mul_of_nonneg_left hyε_le (by positivity : 0 ≤ 2 * ε)
    have h2 : 2 * ε * (2 * sM / Real.sqrt ε) = 4 * sM * Real.sqrt ε := by
      calc 2 * ε * (2 * sM / Real.sqrt ε) = 2 * Real.sqrt ε ^ 2 * (2 * sM / Real.sqrt ε) := by
            rw [hsε_sq]
        _ = 4 * sM * Real.sqrt ε := by field_simp [hsε_pos.ne']; ring
    linarith only [h1, h2]
  have h4sM_le : 4 * sM * Real.sqrt ε ≤ 1 := by
    have hsε_le : Real.sqrt ε ≤ 1 / (4 * sM + 1) := by
      have h := Real.sqrt_le_sqrt hε_le_2
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * sM + 1))] at h
    have h1 : 4 * sM * Real.sqrt ε ≤ 4 * sM * (1 / (4 * sM + 1)) :=
      mul_le_mul_of_nonneg_left hsε_le (by positivity)
    have h2 : 4 * sM * (1 / (4 * sM + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity : 0 < 4 * sM + 1)]
      linarith
    exact h1.trans h2
  -- Step 2 (Remark 1.21, item 3): ‖xε - yε‖ / ε² ≤ L + 1 from Φ(xε, yε) ≥ Φ(xε, xε) and v Lipschitz
  have hratio_le : ‖xε - yε‖ / ε ^ 2 ≤ (L : ℝ) + 1 := by
    have h1 := hxy_max xε xε
    dsimp only [Φ] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero] at h1
    have hv_diff : v xε - v yε ≤ (L : ℝ) * ‖xε - yε‖ := by
      have hlip := lipschitzWith_iff_dist_le_mul.mp hv_lip xε yε
      rw [Real.dist_eq, dist_eq_norm] at hlip
      exact (abs_le.mp hlip).2
    have hquad : ε * (‖xε‖ ^ 2 - ‖yε‖ ^ 2) ≤ 4 * sM * Real.sqrt ε * ‖xε - yε‖ := by
      have htri : ‖xε‖ - ‖yε‖ ≤ ‖xε - yε‖ := norm_sub_norm_le xε yε
      have hdiff_sq : ‖xε‖ ^ 2 - ‖yε‖ ^ 2 ≤ ‖xε - yε‖ * (‖xε‖ + ‖yε‖) := by
        have := mul_le_mul_of_nonneg_right htri (by positivity : 0 ≤ ‖xε‖ + ‖yε‖)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_sq hε_pos.le
      have hsum : ε * (‖xε‖ + ‖yε‖) ≤ 4 * sM * Real.sqrt ε := by linarith only [h2εx_le, h2εy_le]
      have h2 := mul_le_mul_of_nonneg_left hsum (norm_nonneg (xε - yε))
      linarith only [hmul, h2]
    have hsq_le : ‖xε - yε‖ ^ 2 / ε ^ 2 ≤ ((L : ℝ) + 1) * ‖xε - yε‖ := by
      have h3 := mul_le_mul_of_nonneg_right h4sM_le (norm_nonneg (xε - yε))
      linarith only [h1, hv_diff, hquad, h3]
    by_cases hzero : ‖xε - yε‖ = 0
    · rw [hzero, zero_div]
      positivity
    · have hpos : 0 < ‖xε - yε‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hmul : (‖xε - yε‖ / ε ^ 2) * ‖xε - yε‖ ≤ ((L : ℝ) + 1) * ‖xε - yε‖ := by
        have heq : (‖xε - yε‖ / ε ^ 2) * ‖xε - yε‖ = ‖xε - yε‖ ^ 2 / ε ^ 2 := by ring
        linarith only [hsq_le, heq]
      exact le_of_mul_le_mul_right hmul hpos
  -- Step 3 & Step 4: viscosity subsolution test at xε and supersolution test at yε
  let p₀ : EuclideanSpace ℝ (Fin n) := (2 / ε ^ 2) • (xε - yε)
  let pε : EuclideanSpace ℝ (Fin n) := p₀ + (2 * ε) • xε
  have hpε_mem : pε ∈ AnalysisBase.Convex.frechetSuperdiff u xε := by
    refine AnalysisBase.Convex.mem_frechetSuperdiff_of_hasFDerivAt_isMax
      (hasFDerivAt_doubling_x ε xε yε) fun x => ?_
    have h := hxy_max x yε
    dsimp only [Φ] at h
    linarith
  have hsub_ineq : u xε + H xε pε ≤ 0 := hu_sub.le_zero trivial hpε_mem
  let qε : EuclideanSpace ℝ (Fin n) := p₀ - (2 * ε) • yε
  have hqε_mem : qε ∈ AnalysisBase.Convex.frechetSubdiff v yε := by
    refine AnalysisBase.Convex.mem_frechetSubdiff_of_hasFDerivAt_isMin
      (hasFDerivAt_doubling_y ε xε yε) fun y => ?_
    have h := hxy_max xε y
    dsimp only [Φ] at h
    linarith
  have hsup_ineq : 0 ≤ v yε + H yε qε := hv_sup.nonneg trivial hqε_mem
  -- Step 5: both pε and qε lie in ball 0 R_ball, and dist (yε, qε) (xε, pε) < δ_H
  have hp₀_norm : ‖p₀‖ ≤ 2 * (L : ℝ) + 2 := by
    dsimp only [p₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / ε ^ 2)]
    have heq : 2 / ε ^ 2 * ‖xε - yε‖ = 2 * (‖xε - yε‖ / ε ^ 2) := by ring
    linarith only [hratio_le, heq]
  have hpε_ball : pε ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_ball := by
    rw [mem_ball_zero_iff]
    have htri : ‖pε‖ ≤ ‖p₀‖ + ‖(2 * ε) • xε‖ := norm_add_le _ _
    have hsmul : ‖(2 * ε) • xε‖ = 2 * ε * ‖xε‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    dsimp only [R_ball]
    linarith only [htri, hsmul, hp₀_norm, h2εx_le, h4sM_le]
  have hqε_ball : qε ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R_ball := by
    rw [mem_ball_zero_iff]
    have htri : ‖qε‖ ≤ ‖p₀‖ + ‖(2 * ε) • yε‖ := norm_sub_le _ _
    have hsmul : ‖(2 * ε) • yε‖ = 2 * ε * ‖yε‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    dsimp only [R_ball]
    linarith only [htri, hsmul, hp₀_norm, h2εy_le, h4sM_le]
  have hdist_xy : dist yε xε < δ_H := by
    rw [dist_comm, dist_eq_norm]
    have h1 : 2 * sM * ε ≤ 2 * sM * (δ_H / (2 * sM + 1)) :=
      mul_le_mul_of_nonneg_left hε_le_3 (by positivity)
    have h2 : 2 * sM * (δ_H / (2 * sM + 1)) < δ_H := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * sM + 1)]
      nlinarith only [hsM_pos, hδ_H_pos]
    linarith only [hdiff_le, h1, h2]
  have hdist_qp : dist qε pε < δ_H := by
    rw [dist_eq_norm]
    have hqp_eq : qε - pε = -((2 * ε) • xε + (2 * ε) • yε) := by
      dsimp only [qε, pε]
      abel
    have hqp_norm : ‖qε - pε‖ ≤ 8 * sM * Real.sqrt ε := by
      rw [hqp_eq, norm_neg]
      have htri := norm_add_le ((2 * ε) • xε) ((2 * ε) • yε)
      have hx_s : ‖(2 * ε) • xε‖ = 2 * ε * ‖xε‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hy_s : ‖(2 * ε) • yε‖ = 2 * ε * ‖yε‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith only [htri, hx_s, hy_s, h2εx_le, h2εy_le]
    have hsε_le : Real.sqrt ε ≤ δ_H / (8 * sM + 1) := by
      have h := Real.sqrt_le_sqrt hε_le_4
      rwa [Real.sqrt_sq (by positivity : 0 ≤ δ_H / (8 * sM + 1))] at h
    have h1 : 8 * sM * Real.sqrt ε ≤ 8 * sM * (δ_H / (8 * sM + 1)) :=
      mul_le_mul_of_nonneg_left hsε_le (by positivity)
    have h2 : 8 * sM * (δ_H / (8 * sM + 1)) < δ_H := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 8 * sM + 1)]
      nlinarith only [hsM_pos, hδ_H_pos]
    linarith only [hqp_norm, h1, h2]
  have hH_close : |H yε qε - H xε pε| < σ / 2 := by
    have hdist_prod : dist (yε, qε) (xε, pε) < δ_H := by
      rw [Prod.dist_eq]
      exact max_lt hdist_xy hdist_qp
    have h := hδ_H (yε, qε) ⟨trivial, hqε_ball⟩ (xε, pε) ⟨trivial, hpε_ball⟩ hdist_prod
    simpa [Real.dist_eq] using h
  have hH_lt : H yε qε - H xε pε < σ / 2 := (abs_lt.mp hH_close).2
  linarith only [huv_ge, hsub_ineq, hsup_ineq, hH_lt]

/-! ### Remark 1.21, item 3: Comparison with a Lipschitz subsolution (by negation symmetry) -/

/-- **Remark 1.21, item 3 (`u` Lipschitz)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

If `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, `u` is a bounded `L`-Lipschitz
static viscosity subsolution of `u + H(x, Du) = 0` on `ℝⁿ`, and `v` is a bounded continuous
static viscosity supersolution of `u + H(x, Du) = 0` on `ℝⁿ`, then `u x ≤ v x` for all `x`.
Proved from `staticViscosity_comparison_of_lipschitz_right` by negation symmetry. -/
theorem staticViscosity_comparison_of_lipschitz_left {n : ℕ} {L : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_lip : LipschitzWith L u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_cont : Continuous v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x p => -H x (-p)
  have hH'_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H')
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    intro R hR
    have hneg : UniformContinuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (q.1, -q.2)) :=
      uniformContinuous_fst.prodMk uniformContinuous_snd.neg
    have hcomp : UniformContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H q.1 (-q.2))
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
      refine (hH_uc R hR).comp hneg.uniformContinuousOn fun q hq => ?_
      refine ⟨trivial, ?_⟩
      simpa [mem_ball_zero_iff] using hq.2
    exact uniformContinuous_neg.comp_uniformContinuousOn hcomp
  have hnv_bdd : Bornology.IsBounded (Set.range (-v)) := by
    obtain ⟨M, hM⟩ := hv_bdd.subset_closedBall (0 : ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := hM ⟨x, rfl⟩
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hx
  have hnu_bdd : Bornology.IsBounded (Set.range (-u)) := by
    obtain ⟨M, hM⟩ := hu_bdd.subset_closedBall (0 : ℝ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := hM ⟨x, rfl⟩
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hx
  have hnu_lip : LipschitzWith L (-u) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simpa [Real.dist_eq, abs_sub_comm] using lipschitzWith_iff_dist_le_mul.mp hu_lip a b
  have hnv_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H' x p) (-v) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ p hp
    have hsub : -p ∈ AnalysisBase.Convex.frechetSubdiff v x := by
      rw [AnalysisBase.Convex.mem_frechetSubdiff]
      rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hp
      have h := (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg (-v) x p).mp hp
      simpa using h
    have h := hv_sup.nonneg trivial hsub
    dsimp only [H', Pi.neg_apply]
    linarith
  have hnu_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H' x p) (-u) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro x _ p hp
    have hsup : -p ∈ AnalysisBase.Convex.frechetSuperdiff u x := by
      rw [AnalysisBase.Convex.mem_frechetSuperdiff]
      rw [AnalysisBase.Convex.mem_frechetSubdiff] at hp
      have hp' : AnalysisBase.Convex.IsSubgradient (fun y => -u y) x (- -p) := by
        simpa [Pi.neg_def] using hp
      exact (AnalysisBase.Convex.isSupergradient_iff_neg_isSubgradient_neg u x (-p)).mpr hp'
    have h := hu_sub.le_zero trivial hsup
    dsimp only [H', Pi.neg_apply]
    linarith
  intro x
  have h := staticViscosity_comparison_of_lipschitz_right hH'_uc hnv_bdd hv_cont.neg hnu_bdd
    hnu_lip hnv_sub hnu_sup x
  simp only [Pi.neg_apply, neg_le_neg_iff] at h
  exact h

/-! ### Uniqueness corollary -/

/-- **Uniqueness with one Lipschitz solution** (Corollary of Remark 1.21, item 3,
`rem:2-comment`, `chapter1-HJ.tex`, lines 999–1017):

If `H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, and `u, v` are bounded
continuous static viscosity solutions of `u + H(x, Du) = 0` on `ℝⁿ` with `u` globally Lipschitz,
then `u = v`. -/
theorem staticViscosity_unique_of_lipschitz {n : ℕ} {L : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R > 0,
      UniformContinuousOn (Function.uncurry H)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_lip : LipschitzWith L u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_cont : Continuous v)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
    (hv_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v) :
    u = v := by
  ext x
  exact le_antisymm
    (staticViscosity_comparison_of_lipschitz_left hH_uc hu_bdd hu_lip hv_bdd hv_cont
      hu_sol.1 hv_sol.2 x)
    (staticViscosity_comparison_of_lipschitz_right hH_uc hv_bdd hv_cont hu_bdd hu_lip
      hv_sol.1 hu_sol.2 x)

end PDEBase.HamiltonJacobi
