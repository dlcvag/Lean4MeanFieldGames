/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.FrechetTouching
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.DoublingDerivatives

/-!
# Comparison Principle for the Static Equation under a Modulus Condition

This file formalizes the first paragraph of Remark 1.21 (`rem:2-comment`, `chapter1-HJ.tex`,
lines 966–978; the printed `\eqref{con:H-modulus}` at lines 970–973) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: Theorem 1.18 (the comparison principle for
`u + H(x, Du) = 0`) keeps its conclusion when the Lipschitz structure condition
`\eqref{con:H-Lip}` is replaced by the modulus-of-continuity condition
`|H(x, p) - H(y, p)| ≤ ω((1 + ‖p‖)‖x - y‖)`, `|H(x, p) - H(x, q)| ≤ ω(‖p - q‖)`, for all
`x, y, p, q`, where `ω(r) → 0` as `r → 0+`.

The proof is Tran's doubling-of-variables argument for Theorem 1.18, with the Lipschitz estimates
replaced by `ω` and a choice of the penalisation parameter `ε` small enough that the three
arguments of `ω` stay below a radius on which `ω` is small. Theorem 1.18 itself,
`staticViscosity_comparison` in `PDEBase.HamiltonJacobi.StaticComparison`, is derived from this
file with the linear modulus `ω r = C * r`.

The book takes `ω : [0, ∞) → [0, ∞)` with `lim_{r → 0} ω(r) = 0`;
the formalization needs only `Tendsto ω (𝓝[≥] 0) (𝓝 0)` (no monotonicity, no nonnegativity,
which follows from the two inequalities).

## Main declarations

* `PDEBase.HamiltonJacobi.staticViscosity_comparison_of_modulus`: Remark 1.21, modulus version
  of Theorem 1.18.
* `PDEBase.HamiltonJacobi.staticViscosity_unique_of_modulus`: the corresponding uniqueness
  statement (Corollary 1.20 under the modulus condition).
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace
open AnalysisBase.Convex (mem_frechetSuperdiff_of_hasFDerivAt_isMax
  mem_frechetSubdiff_of_hasFDerivAt_isMin)

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Remark 1.21: comparison principle under the modulus condition -/

/-- **Remark 1.21 (modulus version of Theorem 1.18)** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `rem:2-comment`, `chapter1-HJ.tex`, lines 966–978, condition
`\eqref{con:H-modulus}` at lines 970–973; the proof is that of Theorem 1.18, lines 840–941):

Suppose `ω : ℝ → ℝ` satisfies `ω(r) → 0` as `r → 0+` and `H` satisfies
`|H x p - H y p| ≤ ω ((1 + ‖p‖) ‖x - y‖)` and `|H x p - H x q| ≤ ω ‖p - q‖` for all `x y p q`.
If `u, v ∈ BUC(ℝⁿ)` are a static viscosity subsolution and a static viscosity supersolution of
`u + H(x, Du) = 0` on `ℝⁿ`, then `u ≤ v`. -/
theorem staticViscosity_comparison_of_modulus {n : ℕ} {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHx : ∀ x y p, |H x p - H y p| ≤ ω ((1 + ‖p‖) * ‖x - y‖))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_uc : UniformContinuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_uc : UniformContinuous v)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u)
    (hv_sup : IsStaticViscositySupersolution Set.univ (fun x r p => r + H x p) v) :
    ∀ x : EuclideanSpace ℝ (Fin n), u x ≤ v x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁_lt⟩ := hnot
  let σ : ℝ := u x₁ - v x₁
  have hσ_pos : 0 < σ := sub_pos.mpr hx₁_lt
  -- A radius ρ on which ω is below σ / 8
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω (σ / 8) (by positivity)
  have hωρ : ∀ r : ℝ, 0 ≤ r → r < ρ → ω r < σ / 8 := by
    intro r h0 h1
    have h := hρ (Set.mem_Ici.mpr h0) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0])
    rw [Real.dist_eq, sub_zero] at h
    exact (abs_lt.mp h).2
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
  -- Uniform continuity of v at tolerance η = ρ / 8
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hv_uc (ρ / 8) (by positivity)
  obtain ⟨sM, hsM_pos, hsM_sq⟩ : ∃ sM : ℝ, 0 < sM ∧ sM ^ 2 = M :=
    ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, Real.sq_sqrt hM_pos.le⟩
  obtain ⟨ε, hε_pos, hε_le_one, hε_le_1, hε_le_2, hε_le_3, hε_le_4, hε_le_5⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        ε ≤ σ / (4 * (1 + ‖x₁‖ ^ 2)) ∧
        ε ≤ (ρ / (8 * sM + 1)) ^ 2 ∧
        ε ≤ ρ / (4 * sM + 1) ∧
        ε ≤ δ / (2 * sM + 1) ∧
        ε ≤ ρ / (64 * M + 1) := by
    refine ⟨min 1 (min (σ / (4 * (1 + ‖x₁‖ ^ 2)))
      (min ((ρ / (8 * sM + 1)) ^ 2)
        (min (ρ / (4 * sM + 1))
          (min (δ / (2 * sM + 1)) (ρ / (64 * M + 1)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
  -- Auxiliary doubled function Φ(x, y)
  let Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => u p.1 - v p.2 - ‖p.1 - p.2‖ ^ 2 / ε ^ 2 - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
  have hΦ_cont : Continuous Φ := by
    refine (((hu_uc.continuous.comp continuous_fst).sub
      (hv_uc.continuous.comp continuous_snd)).sub
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const (ε ^ 2))).sub
      (continuous_const.mul
        ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)))
  -- Global maximum of Φ is attained on a closed ball K = B̄(0, R) × B̄(0, R)
  let R : ℝ := Real.sqrt ((4 * M + 1) / ε) + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have h00_K : ((0 : EuclideanSpace ℝ (Fin n)), (0 : EuclideanSpace ℝ (Fin n))) ∈ K :=
    ⟨mem_closedBall_self hR_pos.le, mem_closedBall_self hR_pos.le⟩
  obtain ⟨⟨xε, yε⟩, hxy_K, hxy_max_K⟩ := hK_comp.exists_isMaxOn ⟨(0, 0), h00_K⟩ hΦ_cont.continuousOn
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
  -- Lower bound Φ(xε, yε) ≥ Φ(x₁, x₁) ≥ σ / 2
  have hΦ_ge_half : σ / 2 ≤ Φ (xε, yε) := by
    have h1 : Φ (x₁, x₁) ≤ Φ (xε, yε) := hxy_max x₁ x₁
    have h2 : 2 * ε * ‖x₁‖ ^ 2 ≤ σ / 2 := by
      have hε1_mul : ε * (4 * (1 + ‖x₁‖ ^ 2)) ≤ σ := by
        have h := mul_le_mul_of_nonneg_right hε_le_1 (by positivity : 0 ≤ 4 * (1 + ‖x₁‖ ^ 2))
        rwa [div_mul_cancel₀ _ (by positivity : (4 : ℝ) * (1 + ‖x₁‖ ^ 2) ≠ 0)] at h
      nlinarith
    dsimp only [Φ] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero] at h1
    dsimp only [σ] at h2 ⊢
    linarith
  -- Step 1 (Tran lines 866–877): bounds from Φ(xε, yε) ≥ Φ(0, 0)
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
  have hsum_xy_le : ε * (‖xε‖ + ‖yε‖) ≤ 4 * sM * Real.sqrt ε := by
    have h1 : ‖xε‖ + ‖yε‖ ≤ 4 * sM / Real.sqrt ε := by
      calc ‖xε‖ + ‖yε‖ ≤ 2 * sM / Real.sqrt ε + 2 * sM / Real.sqrt ε := add_le_add hxε_le hyε_le
      _ = 4 * sM / Real.sqrt ε := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
    have h3 : ε * (4 * sM / Real.sqrt ε) = 4 * sM * Real.sqrt ε := by
      calc ε * (4 * sM / Real.sqrt ε) = Real.sqrt ε ^ 2 * (4 * sM / Real.sqrt ε) := by rw [hsε_sq]
      _ = 4 * sM * Real.sqrt ε := by field_simp [hsε_pos.ne']
    linarith only [h2, h3]
  -- Step 2 (Tran lines 879–886): refined bound on ‖xε - yε‖² / ε² from Φ(xε, yε) ≥ Φ(xε, xε)
  have hstep2 : ‖xε - yε‖ ^ 2 / ε ^ 2 ≤ (v xε - v yε) + 8 * M * ε * Real.sqrt ε := by
    have h1 := hxy_max xε xε
    dsimp only [Φ] at h1
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero] at h1
    have hquad : ‖xε‖ ^ 2 - ‖yε‖ ^ 2 ≤ ‖xε - yε‖ * (‖xε‖ + ‖yε‖) := by
      have htri : ‖xε‖ - ‖yε‖ ≤ ‖xε - yε‖ := norm_sub_norm_le xε yε
      have hnn : 0 ≤ ‖xε‖ + ‖yε‖ := by positivity
      have hmul := mul_le_mul_of_nonneg_right htri hnn
      linarith
    have hterm : ε * (‖xε‖ ^ 2 - ‖yε‖ ^ 2) ≤ 8 * M * ε * Real.sqrt ε := by
      have h2 := mul_le_mul_of_nonneg_left hquad hε_pos.le
      have h3 : ‖xε - yε‖ * (ε * (‖xε‖ + ‖yε‖)) ≤ (2 * sM * ε) * (4 * sM * Real.sqrt ε) :=
        mul_le_mul hdiff_le hsum_xy_le (by positivity) (by positivity)
      have h4 : (2 * sM * ε) * (4 * sM * Real.sqrt ε) = 8 * M * ε * Real.sqrt ε := by
        calc (2 * sM * ε) * (4 * sM * Real.sqrt ε) = 8 * sM ^ 2 * ε * Real.sqrt ε := by ring
        _ = 8 * M * ε * Real.sqrt ε := by rw [hsM_sq]
      linarith only [h2, h3, h4]
    linarith only [h1, hterm]
  have hsε_le_one : Real.sqrt ε ≤ 1 := by
    have h := Real.sqrt_le_sqrt hε_le_one
    simpa using h
  -- Viscosity subsolution test at xε
  let p₀ : EuclideanSpace ℝ (Fin n) := (2 / ε ^ 2) • (xε - yε)
  let pε : EuclideanSpace ℝ (Fin n) := p₀ + (2 * ε) • xε
  have hpε_mem : pε ∈ AnalysisBase.Convex.frechetSuperdiff u xε := by
    refine mem_frechetSuperdiff_of_hasFDerivAt_isMax (hasFDerivAt_doubling_x ε xε yε) fun x => ?_
    have h := hxy_max x yε
    dsimp only [Φ] at h
    linarith
  have hsub_ineq : u xε + H xε pε ≤ 0 := hu_sub xε trivial pε (by simpa using hpε_mem)
  -- Viscosity supersolution test at yε
  let qε : EuclideanSpace ℝ (Fin n) := p₀ - (2 * ε) • yε
  have hqε_mem : qε ∈ AnalysisBase.Convex.frechetSubdiff v yε := by
    refine mem_frechetSubdiff_of_hasFDerivAt_isMin (hasFDerivAt_doubling_y ε xε yε) fun y => ?_
    have h := hxy_max xε y
    dsimp only [Φ] at h
    linarith
  have hsup_ineq : 0 ≤ v yε + H yε qε := hv_sup yε trivial qε (by simpa using hqε_mem)
  have huv_ge : σ / 2 ≤ u xε - v yε := by
    have hnn1 : 0 ≤ ‖xε - yε‖ ^ 2 / ε ^ 2 := by positivity
    have hnn2 : 0 ≤ ε * (‖xε‖ ^ 2 + ‖yε‖ ^ 2) := by positivity
    dsimp only [Φ] at hΦ_ge_half
    linarith
  -- the three arguments of ω are below ρ
  have hsε_le : Real.sqrt ε ≤ ρ / (8 * sM + 1) := by
    have h := Real.sqrt_le_sqrt hε_le_2
    rwa [Real.sqrt_sq (by positivity : 0 ≤ ρ / (8 * sM + 1))] at h
  have harg_xy : 2 * ε * (‖xε‖ + ‖yε‖) < ρ := by
    have h1 : 2 * ε * (‖xε‖ + ‖yε‖) ≤ 8 * sM * Real.sqrt ε := by
      have := mul_le_mul_of_nonneg_left hsum_xy_le (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [this]
    have h2 : 8 * sM * Real.sqrt ε ≤ 8 * sM * (ρ / (8 * sM + 1)) :=
      mul_le_mul_of_nonneg_left hsε_le (by positivity)
    have h3 : 8 * sM * (ρ / (8 * sM + 1)) < ρ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 8 * sM + 1)]
      nlinarith only [hsM_pos, hρ_pos]
    linarith only [h1, h2, h3]
  have harg_d : ‖xε - yε‖ < ρ / 2 := by
    have h1 : 2 * sM * ε ≤ 2 * sM * (ρ / (4 * sM + 1)) :=
      mul_le_mul_of_nonneg_left hε_le_3 (by positivity)
    have h2 : 2 * sM * (ρ / (4 * sM + 1)) < ρ / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hsM_pos, hρ_pos]
    linarith only [hdiff_le, h1, h2]
  have harg_p : 2 * (‖xε - yε‖ ^ 2 / ε ^ 2) < ρ / 2 := by
    have hdist_lt : dist xε yε < δ := by
      rw [dist_eq_norm]
      have h1 : 2 * sM * ε ≤ 2 * sM * (δ / (2 * sM + 1)) :=
        mul_le_mul_of_nonneg_left hε_le_4 (by positivity)
      have h2 : 2 * sM * (δ / (2 * sM + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * sM + 1)]
        nlinarith only [hsM_pos, hδ_pos]
      linarith only [hdiff_le, h1, h2]
    have hv_lt : v xε - v yε < ρ / 8 := by
      have h := hδ hdist_lt
      rw [Real.dist_eq] at h
      exact (abs_lt.mp h).2
    have h4 : 8 * M * ε * Real.sqrt ε < ρ / 8 := by
      have hmul : 8 * M * ε * Real.sqrt ε ≤ 8 * M * ε * 1 :=
        mul_le_mul_of_nonneg_left hsε_le_one (by positivity)
      have h2 : 8 * M * ε ≤ 8 * M * (ρ / (64 * M + 1)) :=
        mul_le_mul_of_nonneg_left hε_le_5 (by positivity)
      have h3 : 8 * M * (ρ / (64 * M + 1)) < ρ / 8 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
        nlinarith only [hM_pos, hρ_pos]
      linarith only [hmul, h2, h3]
    linarith only [hstep2, hv_lt, h4]
  have hnorm_p0 : ‖p₀‖ = 2 * ‖xε - yε‖ / ε ^ 2 := by
    dsimp [p₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hω1 : H yε qε - H yε p₀ < σ / 8 := by
    have hb := (abs_le.mp (hHp yε qε p₀)).2
    have hnorm : ‖qε - p₀‖ = 2 * ε * ‖yε‖ := by
      have : qε - p₀ = -((2 * ε) • yε) := by dsimp [qε]; abel
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm] at hb
    have := hωρ (2 * ε * ‖yε‖) (by positivity)
      (by nlinarith only [harg_xy, mul_nonneg hε_pos.le (norm_nonneg xε)])
    linarith only [hb, this]
  have hω2 : H yε p₀ - H xε p₀ < σ / 8 := by
    have hb := (abs_le.mp (hHx yε xε p₀)).2
    rw [hnorm_p0, norm_sub_rev yε xε] at hb
    have hr : (1 + 2 * ‖xε - yε‖ / ε ^ 2) * ‖xε - yε‖ =
        ‖xε - yε‖ + 2 * (‖xε - yε‖ ^ 2 / ε ^ 2) := by ring
    rw [hr] at hb
    have := hωρ (‖xε - yε‖ + 2 * (‖xε - yε‖ ^ 2 / ε ^ 2)) (by positivity)
      (by linarith only [harg_d, harg_p])
    linarith only [hb, this]
  have hω3 : H xε p₀ - H xε pε < σ / 8 := by
    have hb := (abs_le.mp (hHp xε p₀ pε)).2
    have hnorm : ‖p₀ - pε‖ = 2 * ε * ‖xε‖ := by
      have : p₀ - pε = -((2 * ε) • xε) := by dsimp [pε]; abel
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnorm] at hb
    have := hωρ (2 * ε * ‖xε‖) (by positivity)
      (by nlinarith only [harg_xy, mul_nonneg hε_pos.le (norm_nonneg yε)])
    linarith only [hb, this]
  linarith only [huv_ge, hsub_ineq, hsup_ineq, hω1, hω2, hω3, hσ_pos]

/-- **Remark 1.21 (uniqueness under the modulus condition)** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter1-HJ.tex`, lines 966–978, with Corollary 1.20, lines 957–964):
under the modulus condition of `staticViscosity_comparison_of_modulus`, two `BUC(ℝⁿ)` static
viscosity solutions of `u + H(x, Du) = 0` on `ℝⁿ` coincide. -/
theorem staticViscosity_unique_of_modulus {n : ℕ} {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hHx : ∀ x y p, |H x p - H y p| ≤ ω ((1 + ‖p‖) * ‖x - y‖))
    (hHp : ∀ x p q, |H x p - H x q| ≤ ω ‖p - q‖)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_uc : UniformContinuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_uc : UniformContinuous v)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u)
    (hv_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) v) :
    u = v := by
  ext x
  exact le_antisymm
    (staticViscosity_comparison_of_modulus hω hHx hHp hu_bdd hu_uc hv_bdd hv_uc hu_sol.1
      hv_sol.2 x)
    (staticViscosity_comparison_of_modulus hω hHx hHp hv_bdd hv_uc hu_bdd hu_uc hv_sol.1
      hu_sol.2 x)

end PDEBase.HamiltonJacobi
