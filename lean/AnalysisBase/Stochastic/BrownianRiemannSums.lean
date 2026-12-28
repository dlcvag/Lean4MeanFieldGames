/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Riemann sums of Brownian motion at the left and right points (Øksendal, Example 3.1.1)

Øksendal, *Stochastic Differential Equations*, Example 3.1.1, shows that the value of a
stochastic integral depends on the point of each interval at which the integrand is evaluated.
On the dyadic points `t_j = min (j 2⁻ⁿ) T` of `[0, T]`, the sums
`∑_j B_{j 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})` at the left points have mean `0`, and the sums
`∑_j B_{(j+1) 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})` at the right points have mean `T`, however large `n`
is.

Both follow from the covariance `E[B_s B_t] = min s t` of a real pre-Brownian motion: each term
has mean `E[B_u (B_t - B_s)] = min u t - min u s`, which is `0` at the left points, and
`t_{j+1} - t_j` at the right points, where the sum telescopes to `t_N - t_0 = T`.

## Main results

* `AnalysisBase.Stochastic.integral_eval_mul_sub_eval`: `E[B_u (B_t - B_s)] = min u t - min u s`.
* `AnalysisBase.Stochastic.integral_sum_left_mul_inc_dyadic`: the sums at the left points have
  mean `0`.
* `AnalysisBase.Stochastic.integral_sum_right_mul_inc_dyadic`: the sums at the right points have
  mean `T`.
-/

namespace AnalysisBase.Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- For a real pre-Brownian motion, `B_u (B_t - B_s)` is integrable. -/
theorem integrable_eval_mul_sub_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (u s t : ℝ≥0) :
    Integrable (fun ω ↦ B u ω * (B t ω - B s ω)) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hL2 : ∀ r, MemLp (B r) 2 P := fun r ↦
    (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  exact (hL2 u).integrable_mul ((hL2 t).sub (hL2 s))

/-- For a real pre-Brownian motion, `E[B_u (B_t - B_s)] = min u t - min u s`, from the
covariance `E[B_s B_t] = min s t`. -/
theorem integral_eval_mul_sub_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (u s t : ℝ≥0) :
    ∫ ω, B u ω * (B t ω - B s ω) ∂P = ((min u t : ℝ≥0) : ℝ) - ((min u s : ℝ≥0) : ℝ) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hL2 : ∀ r, MemLp (B r) 2 P := fun r ↦
    (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  have hprod : ∀ a b, ∫ ω, B a ω * B b ω ∂P = ((min a b : ℝ≥0) : ℝ) := by
    intro a b
    have h := covariance_eq_sub (hL2 a) (hL2 b)
    rw [hB.covariance_eval, hB.integral_eval a, hB.integral_eval b] at h
    simp only [Pi.mul_apply, mul_zero, sub_zero] at h
    exact h.symm
  have hint : ∀ a b, Integrable (fun ω ↦ B a ω * B b ω) P := fun a b ↦
    (hL2 a).integrable_mul (hL2 b)
  simp_rw [mul_sub]
  rw [integral_sub (hint u t) (hint u s), hprod, hprod]

/-- **Riemann sums of Brownian motion at the left points** (Øksendal, Example 3.1.1): for a real
pre-Brownian motion `B` and the dyadic points `t_j = min (j 2⁻ⁿ) T` of `[0, T]`,
`E[∑_{j < N} B_{j 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})] = 0`, for every number `N` of terms. -/
theorem integral_sum_left_mul_inc_dyadic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range N, B ((j : ℝ≥0) / 2 ^ n) ω *
        (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P = 0 := by
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_eval_mul_sub_eval hB]
    have hle : (j : ℝ≥0) / 2 ^ n ≤ ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
      gcongr
      exact_mod_cast Nat.le_succ j
    have h1 : min ((j : ℝ≥0) / 2 ^ n) (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) =
        min ((j : ℝ≥0) / 2 ^ n) T := by
      rw [← min_assoc, min_eq_left hle]
    have h2 : min ((j : ℝ≥0) / 2 ^ n) (min ((j : ℝ≥0) / 2 ^ n) T) =
        min ((j : ℝ≥0) / 2 ^ n) T := by
      rw [← min_assoc, min_self]
    rw [h1, h2, sub_self]
  · intro j _
    exact integrable_eval_mul_sub_eval hB _ _ _

/-- **Riemann sums of Brownian motion at the right points** (Øksendal, Example 3.1.1): for a real
pre-Brownian motion `B` and the dyadic points `t_j = min (j 2⁻ⁿ) T` of `[0, T]`,
`E[∑_{j < N} B_{(j+1) 2⁻ⁿ} (B_{t_{j+1}} - B_{t_j})] = T` once the terms cover `[0, T]`,
`T ≤ N 2⁻ⁿ`. -/
theorem integral_sum_right_mul_inc_dyadic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) (T : ℝ≥0) (n N : ℕ)
    (hN : T ≤ (N : ℝ≥0) / 2 ^ n) :
    ∫ ω, ∑ j ∈ Finset.range N, B (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω *
        (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P =
      (T : ℝ) := by
  rw [integral_finsetSum]
  · have hterm : ∀ j ∈ Finset.range N,
        ∫ ω, B (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω *
          (B (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) ω - B (min ((j : ℝ≥0) / 2 ^ n) T) ω) ∂P =
        ((min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T : ℝ≥0) : ℝ) -
          ((min ((j : ℝ≥0) / 2 ^ n) T : ℝ≥0) : ℝ) := by
      intro j _
      rw [integral_eval_mul_sub_eval hB]
      have hle : (j : ℝ≥0) / 2 ^ n ≤ ((j + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
        gcongr
        exact_mod_cast Nat.le_succ j
      have h1 : min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) (min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T) =
          min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) T := by
        rw [← min_assoc, min_self]
      have h2 : min (((j + 1 : ℕ) : ℝ≥0) / 2 ^ n) (min ((j : ℝ≥0) / 2 ^ n) T) =
          min ((j : ℝ≥0) / 2 ^ n) T := by
        rw [← min_assoc, min_eq_right hle]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    have htel := Finset.sum_range_sub
      (fun j : ℕ ↦ ((min ((j : ℝ≥0) / 2 ^ n) T : ℝ≥0) : ℝ)) N
    rw [htel, min_eq_right hN]
    simp
  · intro j _
    exact integrable_eval_mul_sub_eval hB _ _ _

end AnalysisBase.Stochastic
