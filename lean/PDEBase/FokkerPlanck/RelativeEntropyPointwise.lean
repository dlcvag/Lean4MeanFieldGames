/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Pointwise bounds for the relative entropy `h(r | m) = r log (r / m) - r + m`

For `r, m > 0` the function `h(r | m) = r log (r / m) - r + m` is nonnegative, dominates the squared
Hellinger distance `(√r - √m)²`, is at least `r / 4` once `r > 4 m`, and controls products of
increments: if `m, μ, s ≤ M` (or `m, μ, r ≤ M`) then
`|r - m| |s - μ| ≤ 4 M (h(r | m) + h(s | μ))`.  This is the pointwise estimate used to absorb cross
terms into relative entropy in entropy methods for Fokker–Planck type equations.

The function is `m * klFun (r / m)` for Mathlib's `InformationTheory.klFun`
(`pointwiseRelEnt_eq_mul_klFun`), and nonnegativity is Mathlib's `klFun_nonneg`.
-/

open InformationTheory

namespace PDEBase.FokkerPlanck

/-- Pointwise relative entropy `h(r | m) = r log (r / m) - r + m`. -/
noncomputable def pointwiseRelEnt (r m : ℝ) : ℝ :=
  r * Real.log (r / m) - r + m

/-- `h(r | m) = m * klFun (r / m)` for `m > 0`, with Mathlib's `klFun x = x log x + 1 - x`. -/
theorem pointwiseRelEnt_eq_mul_klFun {r m : ℝ} (hm : 0 < m) :
    pointwiseRelEnt r m = m * klFun (r / m) := by
  unfold pointwiseRelEnt klFun
  field_simp
  ring

private theorem pointwiseRelEnt_nonneg_aux {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    0 ≤ pointwiseRelEnt r m := by
  rw [pointwiseRelEnt_eq_mul_klFun hm]
  exact mul_nonneg hm.le (klFun_nonneg (div_pos hr hm).le)

/-- Quadratic square-root comparison `(√r - √m)^2 ≤ h(r | m)` for `r, m > 0`. -/
private theorem sq_sqrt_sub_le_pre {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    (Real.sqrt r - Real.sqrt m) ^ 2 ≤ pointwiseRelEnt r m := by
  let t : ℝ := Real.sqrt (r / m)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hr hm)
  have ht2 : t ^ 2 = r / m := Real.sq_sqrt (div_pos hr hm).le
  have hr_eq : r = m * t ^ 2 := by rw [ht2]; field_simp [hm.ne']
  have hsr : Real.sqrt r = Real.sqrt m * t := by
    calc Real.sqrt r = Real.sqrt (m * (r / m)) := by
          congr 1; field_simp [hm.ne']
      _ = Real.sqrt m * t := Real.sqrt_mul hm.le _
  have hsq : (Real.sqrt r - Real.sqrt m) ^ 2 = m * (t - 1) ^ 2 := by
    rw [hsr]
    calc (Real.sqrt m * t - Real.sqrt m) ^ 2
        = Real.sqrt m ^ 2 * (t - 1) ^ 2 := by ring
      _ = m * (t - 1) ^ 2 := by rw [Real.sq_sqrt hm.le]
  have hrel : pointwiseRelEnt r m = m * (2 * t ^ 2 * Real.log t - t ^ 2 + 1) := by
    dsimp only [pointwiseRelEnt]
    rw [hr_eq, mul_div_cancel_left₀ _ hm.ne', Real.log_pow]
    push_cast
    ring
  have hent : 0 ≤ pointwiseRelEnt t 1 := pointwiseRelEnt_nonneg_aux ht one_pos
  have hent_eq : pointwiseRelEnt t 1 = t * Real.log t - t + 1 := by simp [pointwiseRelEnt]
  have hdiff : pointwiseRelEnt r m - (Real.sqrt r - Real.sqrt m) ^ 2 =
      2 * m * t * pointwiseRelEnt t 1 := by
    rw [hrel, hsq, hent_eq]
    ring
  have hnn : 0 ≤ 2 * m * t * pointwiseRelEnt t 1 := by positivity
  linarith

/-- Lower bound `5 / 4 < log 4`. -/
private theorem five_quarters_lt_log_four : (5 / 4 : ℝ) < Real.log 4 := by
  have hexp5 : (Real.exp (5 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have he1 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (5 / 4 : ℝ)) ^ 4 < (4 : ℝ) ^ 4 := by
    rw [hexp5]
    have h5 : (Real.exp 1) ^ 5 < (2.8 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.8 : ℝ) ^ 5 < (4 : ℝ) ^ 4 by norm_num]
  have hexp_lt : Real.exp (5 / 4 : ℝ) < 4 := by
    by_contra hge
    push Not at hge
    have h4 : (4 : ℝ) ^ 4 ≤ (Real.exp (5 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos (5 / 4 : ℝ)) hexp_lt
  simpa only [Real.log_exp] using hlog

/-- Linear lower bound `r / 4 ≤ h(r | m)` whenever `4 m < r` and `0 < m`. -/
private theorem quarter_le_pre_of_gt_four_mul {r m : ℝ} (hm : 0 < m) (hgt : 4 * m < r) :
    (1 / 4 : ℝ) * r ≤ pointwiseRelEnt r m := by
  have hr : 0 < r := by linarith
  have h4 : (4 : ℝ) < r / m := (lt_div_iff₀ hm).mpr hgt
  have hlog : (5 / 4 : ℝ) < Real.log (r / m) :=
    five_quarters_lt_log_four.trans (Real.log_lt_log (by norm_num) h4)
  have hmul : r * (5 / 4 : ℝ) < r * Real.log (r / m) := mul_lt_mul_of_pos_left hlog hr
  dsimp only [pointwiseRelEnt]
  linarith

/-- Pointwise unilateral product bound (case `m, μ, s ≤ M`). -/
private theorem abs_mul_diff_le_pre_right {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hsM : s ≤ M) :
    |r - m| * |s - μ| ≤ 4 * M * (pointwiseRelEnt r m + pointwiseRelEnt s μ) := by
  by_cases hr4 : r ≤ 4 * M
  · have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h4sqrt : (2 : ℝ) * Real.sqrt M = Real.sqrt (4 * M) := by
      rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq (by norm_num)]
    have hsr : Real.sqrt r ≤ 2 * Real.sqrt M := h4sqrt ▸ Real.sqrt_le_sqrt hr4
    have hsm : Real.sqrt m ≤ Real.sqrt M := Real.sqrt_le_sqrt hmM
    have hss : Real.sqrt s ≤ Real.sqrt M := Real.sqrt_le_sqrt hsM
    have hsμ : Real.sqrt μ ≤ Real.sqrt M := Real.sqrt_le_sqrt hμM
    have hrm_eq : |r - m| = (Real.sqrt r + Real.sqrt m) * |Real.sqrt r - Real.sqrt m| := by
      have hsq : r - m = (Real.sqrt r + Real.sqrt m) * (Real.sqrt r - Real.sqrt m) := by
        ring_nf; rw [Real.sq_sqrt hr.le, Real.sq_sqrt hm.le]
      rw [hsq, abs_mul, abs_of_nonneg (by positivity)]
    have hsμ_eq : |s - μ| = (Real.sqrt s + Real.sqrt μ) * |Real.sqrt s - Real.sqrt μ| := by
      have hsq : s - μ = (Real.sqrt s + Real.sqrt μ) * (Real.sqrt s - Real.sqrt μ) := by
        ring_nf; rw [Real.sq_sqrt hs.le, Real.sq_sqrt hμ.le]
      rw [hsq, abs_mul, abs_of_nonneg (by positivity)]
    have hrm_le : |r - m| ≤ 3 * Real.sqrt M * |Real.sqrt r - Real.sqrt m| := by
      rw [hrm_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hsμ_le : |s - μ| ≤ 2 * Real.sqrt M * |Real.sqrt s - Real.sqrt μ| := by
      rw [hsμ_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hprod1 : |r - m| * |s - μ| ≤
        6 * M * (|Real.sqrt r - Real.sqrt m| * |Real.sqrt s - Real.sqrt μ|) := by
      calc |r - m| * |s - μ|
          ≤ (3 * Real.sqrt M * |Real.sqrt r - Real.sqrt m|) *
              (2 * Real.sqrt M * |Real.sqrt s - Real.sqrt μ|) :=
            mul_le_mul hrm_le hsμ_le (abs_nonneg _) (by positivity)
        _ = 6 * (Real.sqrt M ^ 2) *
              (|Real.sqrt r - Real.sqrt m| * |Real.sqrt s - Real.sqrt μ|) := by ring
        _ = 6 * M * (|Real.sqrt r - Real.sqrt m| * |Real.sqrt s - Real.sqrt μ|) := by
            rw [Real.sq_sqrt hM.le]
    have ham : 2 * (|Real.sqrt r - Real.sqrt m| * |Real.sqrt s - Real.sqrt μ|) ≤
        (Real.sqrt r - Real.sqrt m) ^ 2 + (Real.sqrt s - Real.sqrt μ) ^ 2 := by
      have := sq_nonneg (|Real.sqrt r - Real.sqrt m| - |Real.sqrt s - Real.sqrt μ|)
      nlinarith [sq_abs (Real.sqrt r - Real.sqrt m), sq_abs (Real.sqrt s - Real.sqrt μ)]
    have hr_ent := sq_sqrt_sub_le_pre hr hm
    have hs_ent := sq_sqrt_sub_le_pre hs hμ
    have hsum_nn : 0 ≤ pointwiseRelEnt r m + pointwiseRelEnt s μ :=
      add_nonneg (pointwiseRelEnt_nonneg_aux hr hm) (pointwiseRelEnt_nonneg_aux hs hμ)
    nlinarith [mul_nonneg hM.le hsum_nn]
  · push Not at hr4
    have hgt : 4 * m < r := lt_of_le_of_lt (by linarith) hr4
    have hq := quarter_le_pre_of_gt_four_mul hm hgt
    have hrm_le : |r - m| ≤ r := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hsμ_le : |s - μ| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |r - m| * |s - μ| ≤ r * M :=
      mul_le_mul hrm_le hsμ_le (abs_nonneg _) hr.le
    have h2 : r * M = 4 * M * ((1 / 4 : ℝ) * r) := by ring
    have hs_nn : 0 ≤ pointwiseRelEnt s μ := pointwiseRelEnt_nonneg_aux hs hμ
    nlinarith [mul_nonneg hM.le hs_nn]

/-- Symmetric pointwise unilateral product bound (case `m, μ, r ≤ M`). -/
private theorem abs_mul_diff_le_pre_left {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hrM : r ≤ M) :
    |r - m| * |s - μ| ≤ 4 * M * (pointwiseRelEnt r m + pointwiseRelEnt s μ) := by
  have h := abs_mul_diff_le_pre_right hs hμ hr hm hM hμM hmM hrM
  nlinarith [mul_comm |r - m| |s - μ|, add_comm (pointwiseRelEnt r m) (pointwiseRelEnt s μ)]

/-- Pointwise relative entropy is nonnegative: `0 ≤ r log (r / m) - r + m` for `r, m > 0`. -/
theorem relEnt_nonneg {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    0 ≤ r * Real.log (r / m) - r + m :=
  pointwiseRelEnt_nonneg_aux hr hm

/-- Hellinger bound `(√r - √m)² ≤ r log (r / m) - r + m` for `r, m > 0`. -/
theorem sq_sqrt_sub_le_relEnt {r m : ℝ} (hr : 0 < r) (hm : 0 < m) :
    (Real.sqrt r - Real.sqrt m) ^ 2 ≤ r * Real.log (r / m) - r + m :=
  sq_sqrt_sub_le_pre hr hm

/-- Linear lower bound `r / 4 ≤ r log (r / m) - r + m` whenever `4 m < r` and `0 < m`
(in particular `m / 4 ≤ h(r | m)` there). -/
theorem quarter_le_relEnt_of_gt_four_mul {r m : ℝ} (hm : 0 < m) (hgt : 4 * m < r) :
    (1 / 4 : ℝ) * r ≤ r * Real.log (r / m) - r + m :=
  quarter_le_pre_of_gt_four_mul hm hgt

/-- Unilateral product bound, case `m, μ, s ≤ M`:
`|r - m| |s - μ| ≤ 4 M (h(r | m) + h(s | μ))`. -/
theorem abs_mul_diff_le_relEnt_right {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hsM : s ≤ M) :
    |r - m| * |s - μ| ≤
      4 * M * ((r * Real.log (r / m) - r + m) + (s * Real.log (s / μ) - s + μ)) :=
  abs_mul_diff_le_pre_right hr hm hs hμ hM hmM hμM hsM

/-- Unilateral product bound, case `m, μ, r ≤ M`:
`|r - m| |s - μ| ≤ 4 M (h(r | m) + h(s | μ))`. -/
theorem abs_mul_diff_le_relEnt_left {r m s μ M : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 0 < s) (hμ : 0 < μ) (hM : 0 < M) (hmM : m ≤ M) (hμM : μ ≤ M) (hrM : r ≤ M) :
    |r - m| * |s - μ| ≤
      4 * M * ((r * Real.log (r / m) - r + m) + (s * Real.log (s / μ) - s + μ)) :=
  abs_mul_diff_le_pre_left hr hm hs hμ hM hmM hμM hrM

end PDEBase.FokkerPlanck
