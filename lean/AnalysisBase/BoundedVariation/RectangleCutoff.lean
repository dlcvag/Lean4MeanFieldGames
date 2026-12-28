/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! # One-dimensional trapezoid and step cutoffs for rectangle traces

The piecewise-linear trapezoid `trap u v δ`, equal to `1` on `[u + δ, v - δ]` and `0` outside
`(u, v)`, its normalization `normTrap u v δ` with integral `1` over `[u, v]`, and the `C¹` step
cutoff `stepTrap a u v δ`, the antiderivative of `normTrap u v δ` from `a`. These are the test
functions behind the strip-average traces of `AnalysisBase.BoundedVariation.RectangleTrace` and
`AnalysisBase.BoundedVariation.RectangleTraceSlices`: as `δ → 0⁺` the shrinking normalized
trapezoids on `[p + δ, q - δ]` converge pointwise, away from `p` and `q`, to the normalized
indicator of `Ioo p q`, with a uniform bound for dominated convergence.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.BoundedVariation.RectangleCutoff

noncomputable section

/-- The trapezoid ramp on `[u, v]` with ramps of width `δ`: `0` outside `(u, v)`, `1` on
`[u + δ, v - δ]`, linear in between. -/
def trap (u v δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - u) / δ) ((v - t) / δ)))

/-- The trapezoid ramp is continuous. -/
theorem continuous_trap (u v δ : ℝ) : Continuous (trap u v δ) := by
  unfold trap
  fun_prop

theorem trap_nonneg (u v δ t : ℝ) : 0 ≤ trap u v δ t :=
  le_max_left _ _

theorem trap_le_one (u v δ t : ℝ) : trap u v δ t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem trap_eq_zero_of_le {u v δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ u) :
    trap u v δ t = 0 := by
  unfold trap
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le

theorem trap_eq_zero_of_ge {u v δ t : ℝ} (hδ : 0 < δ) (ht : v ≤ t) :
    trap u v δ t = 0 := by
  unfold trap
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le

theorem trap_eq_one_of_mem {u v δ t : ℝ} (hδ : 0 < δ)
    (h1 : u + δ ≤ t) (h2 : t ≤ v - δ) : trap u v δ t = 1 := by
  have ha : 1 ≤ (t - u) / δ := (one_le_div hδ).mpr (by linarith)
  have hb : 1 ≤ (v - t) / δ := (one_le_div hδ).mpr (by linarith)
  unfold trap
  rw [min_eq_left (le_min ha hb), max_eq_right (by norm_num)]

/-- The integral of the trapezoid ramp over `[u, v]` is `v - u - δ`. -/
theorem integral_trap {u v δ : ℝ} (hδ : 0 < δ) (huv : u + 2 * δ < v) :
    (∫ t in u..v, trap u v δ t) = v - u - δ := by
  have hint : ∀ p q : ℝ, IntervalIntegrable (trap u v δ) volume p q := fun p q =>
    (continuous_trap u v δ).intervalIntegrable p q
  have h1 : (∫ t in u..v, trap u v δ t) =
      (∫ t in u..u + δ, trap u v δ t) + (∫ t in u + δ..v - δ, trap u v δ t) +
      ∫ t in v - δ..v, trap u v δ t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint u (u + δ)) (hint (u + δ) (v - δ)),
      intervalIntegral.integral_add_adjacent_intervals (hint u (v - δ)) (hint (v - δ) v)]
  have hleft : (∫ t in u..u + δ, trap u v δ t) = δ / 2 := by
    have hcongr : EqOn (trap u v δ) (fun t => (t - u) / δ) (uIcc u (u + δ)) := by
      intro t ht
      rw [uIcc_of_le (by linarith : u ≤ u + δ)] at ht
      have h0 : 0 ≤ (t - u) / δ := div_nonneg (sub_nonneg.mpr ht.1) hδ.le
      have h1' : (t - u) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.2])
      have h2' : 1 ≤ (v - t) / δ := (one_le_div hδ).mpr (by linarith [ht.2])
      unfold trap
      rw [min_eq_left (h1'.trans h2'), min_eq_right h1', max_eq_right h0]
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ t ∈ uIcc u (u + δ),
        HasDerivAt (fun s => (s - u) ^ 2 / (2 * δ)) ((t - u) / δ) t := by
      intro t _
      have hd1 : HasDerivAt (fun s => s - u) 1 t := (hasDerivAt_id t).sub_const u
      have hd2 : HasDerivAt (fun s => (s - u) ^ 2) (2 * (t - u) ^ 1 * 1) t := hd1.pow 2
      convert hd2.div_const (2 * δ) using 1
      field_simp [hδ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun t => (t - u) / δ).intervalIntegrable u (u + δ))]
    field_simp [hδ.ne']
    ring
  have hmid : (∫ t in u + δ..v - δ, trap u v δ t) = v - u - 2 * δ := by
    have hcongr : EqOn (trap u v δ) (fun _ => (1 : ℝ)) (uIcc (u + δ) (v - δ)) := by
      intro t ht
      rw [uIcc_of_le (by linarith : u + δ ≤ v - δ)] at ht
      exact trap_eq_one_of_mem hδ ht.1 ht.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  have hright : (∫ t in v - δ..v, trap u v δ t) = δ / 2 := by
    have hcongr : EqOn (trap u v δ) (fun t => (v - t) / δ) (uIcc (v - δ) v) := by
      intro t ht
      rw [uIcc_of_le (by linarith : v - δ ≤ v)] at ht
      have h0 : 0 ≤ (v - t) / δ := div_nonneg (sub_nonneg.mpr ht.2) hδ.le
      have h1' : (v - t) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [ht.1])
      have h2' : 1 ≤ (t - u) / δ := (one_le_div hδ).mpr (by linarith [ht.1])
      unfold trap
      rw [min_eq_right (h1'.trans h2'), min_eq_right h1', max_eq_right h0]
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ t ∈ uIcc (v - δ) v,
        HasDerivAt (fun s => -((v - s) ^ 2 / (2 * δ))) ((v - t) / δ) t := by
      intro t _
      have hd1 : HasDerivAt (fun s => v - s) (-1) t := (hasDerivAt_id t).const_sub v
      have hd2 : HasDerivAt (fun s => (v - s) ^ 2) (2 * (v - t) ^ 1 * (-1)) t := hd1.pow 2
      convert (hd2.div_const (2 * δ)).neg using 1
      field_simp [hδ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun t => (v - t) / δ).intervalIntegrable (v - δ) v)]
    field_simp [hδ.ne']
    ring
  rw [h1, hleft, hmid, hright]
  ring

/-- The trapezoid ramp normalized to have integral `1` over `[u, v]`. -/
def normTrap (u v δ t : ℝ) : ℝ :=
  (v - u - δ)⁻¹ * trap u v δ t

theorem continuous_normTrap (u v δ : ℝ) : Continuous (normTrap u v δ) :=
  continuous_const.mul (continuous_trap u v δ)

theorem normTrap_nonneg {u v δ : ℝ} (huv : u + 2 * δ < v) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ normTrap u v δ t :=
  mul_nonneg (inv_nonneg.mpr (by linarith)) (trap_nonneg u v δ t)

theorem normTrap_eq_zero_of_le {u v δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ u) :
    normTrap u v δ t = 0 := by
  simp [normTrap, trap_eq_zero_of_le hδ ht]

theorem normTrap_eq_zero_of_ge {u v δ t : ℝ} (hδ : 0 < δ) (ht : v ≤ t) :
    normTrap u v δ t = 0 := by
  simp [normTrap, trap_eq_zero_of_ge hδ ht]

/-- The normalized trapezoid has integral `1` over `[u, v]`. -/
theorem integral_normTrap {u v δ : ℝ} (hδ : 0 < δ) (huv : u + 2 * δ < v) :
    (∫ t in u..v, normTrap u v δ t) = 1 := by
  unfold normTrap
  rw [intervalIntegral.integral_const_mul, integral_trap hδ huv]
  exact inv_mul_cancel₀ (by linarith)

/-- The `C¹` step cutoff `t ↦ ∫ s in a..t, normTrap u v δ s`: `0` up to `u`, `1` from `v`. -/
def stepTrap (a u v δ t : ℝ) : ℝ :=
  ∫ s in a..t, normTrap u v δ s

/-- The derivative of the step cutoff is the normalized trapezoid. -/
theorem hasDerivAt_stepTrap (a u v δ t : ℝ) :
    HasDerivAt (stepTrap a u v δ) (normTrap u v δ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_normTrap u v δ).intervalIntegrable a t)
    ((continuous_normTrap u v δ).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_normTrap u v δ).continuousAt

/-- The step cutoff is of class `C¹`. -/
theorem contDiff_stepTrap (a u v δ : ℝ) : ContDiff ℝ 1 (stepTrap a u v δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_stepTrap a u v δ t).differentiableAt, ?_⟩
  have heq : deriv (stepTrap a u v δ) = normTrap u v δ := by
    ext t
    exact (hasDerivAt_stepTrap a u v δ t).deriv
  rw [heq]
  exact continuous_normTrap u v δ

theorem stepTrap_eq_zero_of_le {a u v δ t : ℝ} (hδ : 0 < δ) (hau : a ≤ u) (ht : t ≤ u) :
    stepTrap a u v δ t = 0 := by
  unfold stepTrap
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => by
    have hsu : s ≤ u := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact normTrap_eq_zero_of_le hδ hsu), intervalIntegral.integral_zero]

theorem stepTrap_eq_one_of_ge {a u v δ t : ℝ} (hδ : 0 < δ) (hau : a ≤ u)
    (huv : u + 2 * δ < v) (ht : v ≤ t) :
    stepTrap a u v δ t = 1 := by
  have hint (p q : ℝ) : IntervalIntegrable (normTrap u v δ) volume p q :=
    (continuous_normTrap u v δ).intervalIntegrable p q
  unfold stepTrap
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a u) (hint u t),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u v) (hint v t)]
  have h1 : (∫ s in a..u, normTrap u v δ s) = 0 := stepTrap_eq_zero_of_le hδ hau le_rfl
  have h2 : (∫ s in u..v, normTrap u v δ s) = 1 := integral_normTrap hδ huv
  have h3 : (∫ s in v..t, normTrap u v δ s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => by
      rw [uIcc_of_le ht] at hs
      exact normTrap_eq_zero_of_ge hδ hs.1), intervalIntegral.integral_zero]
  rw [h1, h2, h3]
  ring

/-- The step cutoff takes values in `[0, 1]`. -/
theorem stepTrap_bounds {a u v δ t : ℝ} (hδ : 0 < δ) (hau : a ≤ u)
    (huv : u + 2 * δ < v) :
    0 ≤ stepTrap a u v δ t ∧ stepTrap a u v δ t ≤ 1 := by
  by_cases htu : t ≤ u
  · rw [stepTrap_eq_zero_of_le hδ hau htu]; exact ⟨le_rfl, by norm_num⟩
  push Not at htu
  by_cases hvt : v ≤ t
  · rw [stepTrap_eq_one_of_ge hδ hau huv hvt]; exact ⟨by norm_num, le_rfl⟩
  push Not at hvt
  have hint (p q : ℝ) : IntervalIntegrable (normTrap u v δ) volume p q :=
    (continuous_normTrap u v δ).intervalIntegrable p q
  have h0 : 0 ≤ stepTrap a u v δ t := by
    unfold stepTrap
    exact intervalIntegral.integral_nonneg (by linarith) fun s _ => normTrap_nonneg huv hδ s
  have h1 : stepTrap a u v δ t ≤ 1 := by
    have hsplit : stepTrap a u v δ v = stepTrap a u v δ t + ∫ s in t..v, normTrap u v δ s :=
      (intervalIntegral.integral_add_adjacent_intervals (hint a t) (hint t v)).symm
    have hrem : 0 ≤ ∫ s in t..v, normTrap u v δ s :=
      intervalIntegral.integral_nonneg hvt.le fun s _ => normTrap_nonneg huv hδ s
    have hv1 : stepTrap a u v δ v = 1 := stepTrap_eq_one_of_ge hδ hau huv le_rfl
    linarith
  exact ⟨h0, h1⟩

/-- Pointwise limit, away from the two endpoints, of the shrinking normalized trapezoids on
`[p + δ, q - δ]` as `δ → 0⁺`: the normalized indicator of `Ioo p q`. -/
theorem normTrap_tendsto_indicator {p q : ℝ} (hpq : p < q) {t : ℝ}
    (htp : t ≠ p) (htq : t ≠ q) :
    Tendsto (fun δ => normTrap (p + δ) (q - δ) δ t) (𝓝[>] 0)
      (𝓝 ((q - p)⁻¹ * (Ioo p q).indicator (fun _ => (1 : ℝ)) t)) := by
  have hscale : Tendsto (fun δ : ℝ => ((q - δ) - (p + δ) - δ)⁻¹) (𝓝[>] 0) (𝓝 (q - p)⁻¹) := by
    have h1 : Tendsto (fun δ : ℝ => (q - δ) - (p + δ) - δ) (𝓝[>] 0) (𝓝 (q - p)) := by
      have hc : Continuous (fun δ : ℝ => (q - δ) - (p + δ) - δ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.inv₀ (sub_ne_zero.mpr hpq.ne')
  by_cases ht : t ∈ Ioo p q
  · have htr : ∀ᶠ δ in 𝓝[>] 0, trap (p + δ) (q - δ) δ t = 1 := by
      have hmin : 0 < min ((t - p) / 2) ((q - t) / 2) :=
        lt_min (half_pos (sub_pos.mpr ht.1)) (half_pos (sub_pos.mpr ht.2))
      filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
      have h1 : δ < (t - p) / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
      have h2 : δ < (q - t) / 2 := lt_of_lt_of_le hδ.2 (min_le_right _ _)
      exact trap_eq_one_of_mem hδ.1 (by linarith) (by linarith)
    have hval : (q - p)⁻¹ * (Ioo p q).indicator (fun _ => (1 : ℝ)) t = (q - p)⁻¹ := by
      simp [ht]
    rw [hval]
    refine Tendsto.congr' (htr.mono fun δ hδ => ?_) hscale
    simp [normTrap, hδ]
  · have htr : ∀ᶠ δ in 𝓝[>] 0, trap (p + δ) (q - δ) δ t = 0 := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      have hcases : t < p ∨ q < t := by
        by_contra h
        push Not at h
        exact ht ⟨lt_of_le_of_ne h.1 htp.symm, lt_of_le_of_ne h.2 htq⟩
      rcases hcases with hlt | hgt
      · exact trap_eq_zero_of_le hδ' (by linarith)
      · exact trap_eq_zero_of_ge hδ' (by linarith)
    have hval : (q - p)⁻¹ * (Ioo p q).indicator (fun _ => (1 : ℝ)) t = 0 := by
      simp [ht]
    rw [hval]
    refine Tendsto.congr' (htr.mono fun δ hδ => ?_) tendsto_const_nhds
    simp [normTrap, hδ]

/-- Uniform bound `2 / (q - p)` on the shrinking normalized trapezoids, for `6δ < q - p`. -/
theorem normTrap_le_two_div {p q δ : ℝ} (hδ : 0 < δ) (hδq : 6 * δ < q - p) (t : ℝ) :
    |normTrap (p + δ) (q - δ) δ t| ≤ 2 * (q - p)⁻¹ := by
  have huv : p + δ + 2 * δ < q - δ := by linarith
  have hden_pos : 0 < (q - δ) - (p + δ) - δ := by linarith
  have hden_ge : (q - p) / 2 ≤ (q - δ) - (p + δ) - δ := by linarith
  rw [abs_of_nonneg (normTrap_nonneg huv hδ t)]
  unfold normTrap
  calc
    ((q - δ) - (p + δ) - δ)⁻¹ * trap (p + δ) (q - δ) δ t
        ≤ ((q - δ) - (p + δ) - δ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (trap_le_one _ _ _ _) (inv_nonneg.mpr hden_pos.le)
    _ = ((q - δ) - (p + δ) - δ)⁻¹ := mul_one _
    _ ≤ ((q - p) / 2)⁻¹ := inv_anti₀ (by linarith) hden_ge
    _ = 2 * (q - p)⁻¹ := by field_simp

end

end AnalysisBase.BoundedVariation.RectangleCutoff
