/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# A Grönwall inequality with a weakly singular kernel

If a bounded measurable `z ≥ 0` on `(0, T]` satisfies
`z(t) ≤ a + ∫₀ᵗ (t - s)^{-1/2} (A + B z(s)) ds`, then `z(t) ≤ 2 (a + 2 A √T) exp (γ T)` with
`γ = 16 B² + 1`.  This is the inequality that closes the regularity estimates for parabolic
equations whose Duhamel integrals have the kernel `(t - s)^{-1/2}` (the gradient of the heat
kernel).

The proof weights `z` by `exp (-γ t)`: with `Y` a bound for `exp (-γ s) z(s)`, the right side
gives the bound `a + 2 A √T + Y / 2`, because
`∫₀ᵗ r^{-1/2} exp (-γ r) dr ≤ Γ(1/2) γ^{-1/2} ≤ 2 γ^{-1/2}`; iterating from the a priori bound
`Y₀` gives `2 (a + 2 A √T) + 2^{-k} Y₀` for every `k`.  The a priori boundedness is a hypothesis.

## Main declarations

* `AnalysisBase.TimeSpaces.integral_rpow_neg_half_mul_exp_le`: the integral bound above.
* `AnalysisBase.TimeSpaces.weaklySingular_gronwall`: the inequality.
-/

open MeasureTheory Set Real
open scoped Interval

namespace AnalysisBase.TimeSpaces

/-- `∫₀ᵗ r^{-1/2} exp (-γ r) dr ≤ 2 γ^{-1/2}` for `γ > 0`, `t ≥ 0`. -/
theorem integral_rpow_neg_half_mul_exp_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r)) ≤ 2 * γ ^ (-(1 / 2 : ℝ)) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := γ)
      (by norm_num) one_pos hγ
    simpa [Real.rpow_one, neg_mul] using this
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r)) := fun r hr =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  have h1 : ∫ r in (0 : ℝ)..t, r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r)) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r)) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set hint ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hnn r hr
    · exact Filter.Eventually.of_forall (fun r hr => hr.1)
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r)) =
      (1 / γ) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := γ) (by norm_num) hγ
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    norm_num
  have h3 : (1 / γ) ^ (1 / 2 : ℝ) = γ ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hγ.le, Real.rpow_neg hγ.le]
  have h4 : Real.Gamma (1 / 2) ≤ 2 := by
    rw [Real.Gamma_one_half_eq]
    have : π ≤ 4 := Real.pi_le_four
    calc √π ≤ √4 := Real.sqrt_le_sqrt this
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : 0 ≤ γ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hγ.le _
  calc _ ≤ _ := h1
    _ = γ ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2) := by rw [h2, h3]
    _ ≤ γ ^ (-(1 / 2 : ℝ)) * 2 := mul_le_mul_of_nonneg_left h4 h5
    _ = _ := by ring

/-- The convolution integral `∫₀ᵗ (t - s)^{-1/2} e^{γ s} ds ≤ 2 γ^{-1/2} e^{γ t}`. -/
theorem integral_sub_rpow_mul_exp_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) ≤
      2 * γ ^ (-(1 / 2 : ℝ)) * rexp (γ * t) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun r : ℝ => r ^ (-(1 / 2 : ℝ)) * rexp (γ * (t - r))) (a := 0) (b := t) t
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  rw [h]
  have : ∀ r : ℝ, r ^ (-(1 / 2 : ℝ)) * rexp (γ * (t - r)) =
      rexp (γ * t) * (r ^ (-(1 / 2 : ℝ)) * rexp (-(γ * r))) := by
    intro r
    rw [show γ * (t - r) = γ * t + -(γ * r) by ring, Real.exp_add]
    ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  have := integral_rpow_neg_half_mul_exp_le hγ ht
  have hpos := Real.exp_pos (γ * t)
  nlinarith

/-- **Grönwall's inequality with the kernel `(t - s)^{-1/2}`.** Let `z` be measurable, with
`0 ≤ z ≤ Y₀` on `(0, T]`, and suppose that for every `t ∈ (0, T]`
`z t ≤ a + ∫₀ᵗ (t - s)^{-1/2} (A + B z s) ds`, with `a, A, B ≥ 0`.
Then `z t ≤ 2 (a + 2 A √T) exp ((16 B² + 1) T)` on `(0, T]`. -/
theorem weaklySingular_gronwall {z : ℝ → ℝ} (hzm : Measurable z) {T a A B Y₀ : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz0 : ∀ s ∈ Ioc 0 T, 0 ≤ z s) (hzY : ∀ s ∈ Ioc 0 T, z s ≤ Y₀)
    (hz : ∀ t ∈ Ioc 0 T, z t ≤ a + ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * (A + B * z s)) :
    ∀ t ∈ Ioc 0 T, z t ≤ 2 * (a + 2 * A * √T) * rexp ((16 * B ^ 2 + 1) * T) := by
  set γ : ℝ := 16 * B ^ 2 + 1 with hγdef
  have hγ : 0 < γ := by positivity
  set P : ℝ := a + 2 * A * √T with hP
  have hP0 : 0 ≤ P := by positivity
  have hY0 : 0 ≤ Y₀ := (hz0 T ⟨hT, le_rfl⟩).trans (hzY T ⟨hT, le_rfl⟩)
  -- BJ ≤ 1/2
  have hBJ : B * (2 * γ ^ (-(1 / 2 : ℝ))) ≤ 1 / 2 := by
    have hsq : 4 * B ≤ √γ := by
      rw [show 4 * B = √((4 * B) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsp : 0 < √γ := Real.sqrt_pos.mpr hγ
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    rw [show B * (2 / √γ) = 2 * B / √γ by ring]
    rw [div_le_iff₀ hsp]
    nlinarith
  -- measurability/integrability of the convolution integrand
  have hmeas_int : ∀ t ∈ Ioc 0 T, IntervalIntegrable
      (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (A + B * z s)) volume 0 t := by
    intro t ht
    have hker : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
      simpa using this.symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le] at hker ⊢
    have hbd : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ‖A + B * z s‖ ≤ A + B * Y₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_of_nonneg (by have := hz0 s hs'; positivity)]
      have := hzY s hs'
      nlinarith
    refine Integrable.mono' (hker.mul_const (A + B * Y₀)) ?_ ?_
    · exact (hker.aestronglyMeasurable).mul
        ((hzm.const_mul B).const_add A).aestronglyMeasurable
    · filter_upwards [hbd, ae_restrict_mem measurableSet_Ioc] with s hs hs0
      rw [norm_mul]
      have : ‖(t - s) ^ (-(1 / 2 : ℝ))‖ = (t - s) ^ (-(1 / 2 : ℝ)) :=
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs0.2]) _)
      rw [this]
      exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by linarith [hs0.2]) _)
  -- the induction
  have key : ∀ k : ℕ, ∀ t ∈ Ioc 0 T, z t ≤ rexp (γ * t) * (2 * P + Y₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have h1 : 1 ≤ rexp (γ * t) := Real.one_le_exp (by have := ht.1; positivity)
      have := hzY t ht
      have h2 : 0 ≤ 2 * P := by positivity
      simp only [pow_zero, div_one]
      nlinarith
    | succ k ih =>
      intro t ht
      have ht0 := ht.1
      have h1 := hz t ht
      set Yk : ℝ := 2 * P + Y₀ / 2 ^ k with hYk
      have hYk0 : 0 ≤ Yk := by positivity
      -- integral comparison
      have hcmp : ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * (A + B * z s) ≤
          ∫ s in (0 : ℝ)..t, ((t - s) ^ (-(1 / 2 : ℝ)) * A +
            (t - s) ^ (-(1 / 2 : ℝ)) * (B * Yk * rexp (γ * s))) := by
        have hker : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
          have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
            (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
          simpa using this.symm
        refine intervalIntegral.integral_mono_on_of_le_Ioo ht0.le (hmeas_int t ht) ?_ ?_
        · refine (hker.mul_const A).add ?_
          have hc : Continuous (fun s : ℝ => B * Yk * rexp (γ * s)) := by fun_prop
          have := hker.mul_continuousOn (hc.continuousOn (s := Set.uIcc 0 t))
          simpa using this
        · intro s hs
          have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hker0 : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
          have hzs := ih s hs'
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hker0
          have : B * z s ≤ B * (Yk * rexp (γ * s)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hzs]) hB
          nlinarith [this]
      -- evaluate the right side
      have hint1 : ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) = 2 * √t := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (a := 0) (b := t) t
        simp only [sub_self, sub_zero] at h
        rw [h, integral_rpow (Or.inl (by norm_num))]
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
          ← Real.sqrt_eq_rpow]
        ring
      have hker : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
        have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
        simpa using this.symm
      have hint2 : ∫ s in (0 : ℝ)..t, ((t - s) ^ (-(1 / 2 : ℝ)) * A +
            (t - s) ^ (-(1 / 2 : ℝ)) * (B * Yk * rexp (γ * s))) =
          A * (2 * √t) + B * Yk * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) := by
        have hc : Continuous (fun s : ℝ => B * Yk * rexp (γ * s)) := by fun_prop
        have hi2 : IntervalIntegrable
            (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ)) * (B * Yk * rexp (γ * s))) volume 0 t := by
          have := hker.mul_continuousOn (hc.continuousOn (s := Set.uIcc 0 t))
          simpa using this
        rw [intervalIntegral.integral_add (hker.mul_const A) hi2,
          intervalIntegral.integral_mul_const, hint1]
        have : ∀ s : ℝ, (t - s) ^ (-(1 / 2 : ℝ)) * (B * Yk * rexp (γ * s)) =
            B * Yk * ((t - s) ^ (-(1 / 2 : ℝ)) * rexp (γ * s)) := fun s => by ring
        simp_rw [this]
        rw [intervalIntegral.integral_const_mul]
        ring
      have hJ := integral_sub_rpow_mul_exp_le hγ ht0.le
      have hexp1 : 1 ≤ rexp (γ * t) := Real.one_le_exp (by positivity)
      have hsqrt : √t ≤ √T := Real.sqrt_le_sqrt ht.2
      have hBJ' : B * Yk * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * rexp (γ * s) ≤
          Yk / 2 * rexp (γ * t) := by
        calc _ ≤ B * Yk * (2 * γ ^ (-(1 / 2 : ℝ)) * rexp (γ * t)) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = (B * (2 * γ ^ (-(1 / 2 : ℝ)))) * Yk * rexp (γ * t) := by ring
          _ ≤ (1 / 2) * Yk * rexp (γ * t) := by gcongr
          _ = _ := by ring
      have hfin : z t ≤ a + (A * (2 * √t) + Yk / 2 * rexp (γ * t)) := by
        have h4 := hcmp
        rw [hint2] at h4
        linarith [h1, h4, hBJ']
      have hsplit : Yk / 2 = P + Y₀ / 2 ^ (k + 1) := by
        rw [hYk, pow_succ]; ring
      have hAs : A * (2 * √t) ≤ 2 * A * √T := by nlinarith
      calc z t ≤ a + (A * (2 * √t) + Yk / 2 * rexp (γ * t)) := hfin
        _ ≤ rexp (γ * t) * (a + 2 * A * √T) + Yk / 2 * rexp (γ * t) := by
            have : a + A * (2 * √t) ≤ rexp (γ * t) * (a + 2 * A * √T) := by
              have h0 : 0 ≤ a + 2 * A * √T := hP0
              nlinarith [mul_le_mul_of_nonneg_right hexp1 h0]
            linarith
        _ = rexp (γ * t) * (2 * P + Y₀ / 2 ^ (k + 1)) := by rw [hsplit]; ring
  intro t ht
  have hlim : Filter.Tendsto (fun k : ℕ => rexp (γ * t) * (2 * P + Y₀ / 2 ^ k))
      Filter.atTop (nhds (rexp (γ * t) * (2 * P + 0))) := by
    refine Filter.Tendsto.const_mul _ (Filter.Tendsto.const_add _ ?_)
    have : Filter.Tendsto (fun k : ℕ => Y₀ * ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds (Y₀ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    simpa [div_eq_mul_inv, inv_pow] using this
  have hle := ge_of_tendsto' hlim (fun k => key k t ht)
  have hexp : rexp (γ * t) ≤ rexp (γ * T) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
  calc z t ≤ rexp (γ * t) * (2 * P + 0) := hle
    _ ≤ rexp (γ * T) * (2 * P) := by
        rw [add_zero]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = 2 * P * rexp (γ * T) := by ring

end AnalysisBase.TimeSpaces
