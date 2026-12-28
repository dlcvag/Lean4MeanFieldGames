/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Why the conditions of the existence and uniqueness theorem are needed

The two deterministic equations (`σ = 0`) of the Remarks after Theorem 5.2.1 in Øksendal,
*Stochastic Differential Equations*, pp. 70–71. For `dX_t/dt = X_t²`, `X_0 = 1` the growth
condition (5.2.1) fails and `X_t = 1/(1 - t)` is the only solution: `X ≥ 1` since
`X' = X² ≥ 0`, then `1/X + t` has right derivative `0`, so `1/X_t = 1 - t` stays positive and
`T < 1`. For `dX_t/dt = 3 X_t^{2/3}`, `X_0 = 0` the Lipschitz condition (5.2.2) fails at `0`,
and `X_t = 0` for `t ≤ a`, `(t - a)³` for `t > a` is a solution for every `a > 0`; at `t = a`
the derivative is `0` since the function is bounded by `|t - a|³`.

## Main results

* `AnalysisBase.Stochastic.not_exists_abs_sq_le_mul_one_add_abs`
* `AnalysisBase.Stochastic.hasDerivAt_one_div_one_sub`
* `AnalysisBase.Stochastic.lt_one_and_eq_one_div_one_sub`
* `AnalysisBase.Stochastic.not_exists_abs_rpow_two_thirds_sub_le`
* `AnalysisBase.Stochastic.hasDerivAt_ite_sub_pow_three`
* `AnalysisBase.Stochastic.injOn_ite_sub_pow_three`
-/

open Set

namespace AnalysisBase.Stochastic

/-- For `t ≥ 0`, `(t ^ 3) ^ (2/3) = t ^ 2`. -/
private lemma rpow_two_thirds_pow_three {t : ℝ} (ht : 0 ≤ t) :
    (t ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := by
  rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht, ← Real.rpow_natCast t 2]
  norm_num

/-- **`b(x) = x²` does not satisfy the growth condition (5.2.1)** (Øksendal, Remarks after
Theorem 5.2.1, a)): there is no `C` with `|x²| ≤ C (1 + |x|)` for all real `x`. -/
theorem not_exists_abs_sq_le_mul_one_add_abs :
    ¬ ∃ C : ℝ, ∀ x : ℝ, |x ^ 2| ≤ C * (1 + |x|) := by
  rintro ⟨C, hC⟩
  have h := hC (|C| + 2)
  have h1 : |(|C| + 2) ^ 2| = (|C| + 2) ^ 2 := abs_of_nonneg (sq_nonneg _)
  have h2 : |(|C| + 2)| = |C| + 2 := abs_of_nonneg (by positivity)
  rw [h1, h2] at h
  nlinarith [le_abs_self C, abs_nonneg C]

/-- **`X_t = 1/(1 - t)` solves `dX_t/dt = X_t²`, `X_0 = 1`, for `t < 1`** (Øksendal, (5.2.6)). -/
theorem hasDerivAt_one_div_one_sub :
    (fun t : ℝ ↦ 1 / (1 - t)) 0 = 1 ∧
      ∀ t : ℝ, t < 1 → HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) ((1 / (1 - t)) ^ 2) t := by
  refine ⟨by simp, fun t ht => ?_⟩
  have h1 : (1 - t) ≠ 0 := by linarith
  have h : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have := h.inv h1
  convert this using 1
  · ext s; simp
  · field_simp

/-- **The solution of `dX_t/dt = X_t²`, `X_0 = 1`, is `1/(1 - t)`, and it explodes at `t = 1`**
(Øksendal, (5.2.6)): a function continuous on `[0, T]`, with `X_0 = 1` and right derivative `X_t²`
at each `t ∈ [0, T)`, has `T < 1` and `X_t = 1/(1 - t)` on `[0, T]`. So the equation has no global
solution. -/
theorem lt_one_and_eq_one_div_one_sub {X : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn X (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X t ^ 2) (Ici t) t) (h0 : X 0 = 1) :
    T < 1 ∧ ∀ t ∈ Icc 0 T, X t = 1 / (1 - t) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨by linarith, fun t ht => absurd ht.1 (by linarith [ht.2])⟩
  -- `X ≥ 1` on `[0, T]`
  have hX1 : ∀ t ∈ Icc 0 T, 1 ≤ X t := by
    have := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -X t)
      (f' := fun t => -(X t ^ 2)) (a := 0) (b := T) (B := fun _ => -1) (B' := fun _ => 0)
      hc.neg (fun t ht => (hd t ht).neg) (by simp [h0]) continuousOn_const
      (fun x _ => (hasDerivAt_const x (-1 : ℝ)).hasDerivWithinAt)
      (fun x _ => by simp [sq_nonneg])
    intro t ht
    have := this ht
    linarith
  have hpos : ∀ t ∈ Icc 0 T, X t ≠ 0 := fun t ht => by linarith [hX1 t ht]
  -- `1/X + t` is constant
  have hY : ContinuousOn (fun t => 1 / X t + t) (Icc 0 T) :=
    (continuousOn_const.div hc hpos).add continuousOn_id
  have hYd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => 1 / X t + t) 0 (Ici t) t := by
    intro t ht
    have hXt : X t ≠ 0 := hpos t (Ico_subset_Icc_self ht)
    have h1 := ((hd t ht).inv hXt)
    have h2 := h1.add (hasDerivWithinAt_id t (Ici t))
    convert h2 using 1
    · ext s; simp
    · field_simp; ring
  have hconst := constant_of_has_deriv_right_zero hY hYd
  have key : ∀ t ∈ Icc 0 T, 1 / X t = 1 - t := fun t ht => by
    have := hconst t ht
    simp only [h0, div_one, add_zero, one_div] at this ⊢
    linarith
  refine ⟨?_, fun t ht => ?_⟩
  · have h1 := key T ⟨hT, le_rfl⟩
    have h2 : 0 < 1 / X T := by
      have := hX1 T ⟨hT, le_rfl⟩
      positivity
    linarith
  · have h1 := key t ht
    have h2 : 1 - t ≠ 0 := by
      intro h
      rw [h] at h1
      have := hX1 t ht
      have : 0 < 1 / X t := by positivity
      linarith
    rw [← h1]; simp

/-- **`b(x) = 3 x^{2/3}` does not satisfy the Lipschitz condition (5.2.2) at `x = 0`** (Øksendal,
Remarks after Theorem 5.2.1, b)): there is no `D` with `|b(x) - b(0)| ≤ D |x - 0|` for all real
`x`. -/
theorem not_exists_abs_rpow_two_thirds_sub_le :
    ¬ ∃ D : ℝ, ∀ x : ℝ,
      |3 * |x| ^ (2 / 3 : ℝ) - 3 * |(0 : ℝ)| ^ (2 / 3 : ℝ)| ≤ D * |x - 0| := by
  rintro ⟨D, hD⟩
  set t : ℝ := 1 / (|D| + 1) with ht
  have ht0 : 0 < t := by positivity
  have h := hD (t ^ 3)
  have h3 : |t ^ 3| = t ^ 3 := abs_of_nonneg (by positivity)
  simp only [abs_zero, sub_zero, h3] at h
  rw [Real.zero_rpow (by norm_num), rpow_two_thirds_pow_three ht0.le] at h
  simp only [mul_zero, sub_zero] at h
  rw [abs_of_nonneg (by positivity)] at h
  have htD : t * (|D| + 1) = 1 := by rw [ht]; field_simp
  have hDt : D * t < 1 := by nlinarith [le_abs_self D, abs_nonneg D]
  have : 3 * t ^ 2 ≤ D * t ^ 3 := h
  nlinarith [sq_pos_of_pos ht0, mul_pos ht0 (sq_pos_of_pos ht0)]

/-- **`dX_t/dt = 3 X_t^{2/3}`, `X_0 = 0`, has a solution for each `a > 0`** (Øksendal, (5.2.7)):
`X_t = 0` for `t ≤ a` and `X_t = (t - a)³` for `t > a`. -/
theorem hasDerivAt_ite_sub_pow_three {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ if t ≤ a then 0 else (t - a) ^ 3) 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ if s ≤ a then 0 else (s - a) ^ 3)
        (3 * |(if t ≤ a then 0 else (t - a) ^ 3 : ℝ)| ^ (2 / 3 : ℝ)) t := by
  refine ⟨by simp [ha.le], fun t => ?_⟩
  rcases lt_trichotomy t a with hlt | heq | hgt
  · have hv : 3 * |(if t ≤ a then 0 else (t - a) ^ 3 : ℝ)| ^ (2 / 3 : ℝ) = 0 := by
      simp [hlt.le, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    rw [hv]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    simp [le_of_lt (show s < a from hs)]
  · subst heq
    have hv : 3 * |(if t ≤ t then 0 else (t - t) ^ 3 : ℝ)| ^ (2 / 3 : ℝ) = 0 := by
      simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    rw [hv, hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨min 1 c, by positivity, fun y hy => ?_⟩
    have hy' : |y - t| < min 1 c := by simpa [Real.dist_eq] using hy
    have h1 : |y - t| < 1 := lt_of_lt_of_le hy' (min_le_left _ _)
    have h2 : |y - t| < c := lt_of_lt_of_le hy' (min_le_right _ _)
    by_cases hyt : y ≤ t
    · simp only [hyt, ite_true, le_refl, sub_self, smul_zero, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg _)
    · simp only [hyt, ite_false, le_refl, ite_true, smul_zero, sub_zero, Real.norm_eq_abs]
      have hn : 0 ≤ |y - t| := abs_nonneg _
      rw [abs_pow]
      have : |y - t| ^ 2 ≤ c := by nlinarith
      nlinarith [mul_nonneg hn hn]
  · have hv : 3 * |(if t ≤ a then 0 else (t - a) ^ 3 : ℝ)| ^ (2 / 3 : ℝ) =
        3 * (t - a) ^ 2 := by
      have hta : 0 ≤ t - a := by linarith
      simp only [not_le.2 hgt, ite_false]
      rw [abs_of_nonneg (by positivity), rpow_two_thirds_pow_three hta]
    rw [hv]
    have h : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 3) (3 * (t - a) ^ 2) t := by
      have := ((hasDerivAt_id t).sub_const a).pow 3
      convert this using 1
      · ext s; simp
      · simp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    simp [not_le.2 (show a < s from hs)]

/-- **`dX_t/dt = 3 X_t^{2/3}`, `X_0 = 0`, has more than one solution** (Øksendal, (5.2.7)): the
solutions of `hasDerivAt_ite_sub_pow_three` for different `a > 0` are different functions. -/
theorem injOn_ite_sub_pow_three :
    InjOn (fun a : ℝ ↦ fun t : ℝ ↦ if t ≤ a then (0 : ℝ) else (t - a) ^ 3) (Ioi 0) := by
  intro a ha b hb hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have := congrFun hab ((a + b) / 2)
  have h1 : ¬ (a + b) / 2 ≤ a := by linarith
  have h2 : (a + b) / 2 ≤ b := by linarith
  simp only [h1, h2, ite_false, ite_true] at this
  have : 0 < ((a + b) / 2 - a) ^ 3 := by
    have : 0 < (a + b) / 2 - a := by linarith
    positivity
  linarith

end AnalysisBase.Stochastic
