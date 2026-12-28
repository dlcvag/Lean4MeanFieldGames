/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Differential and integral inequalities for regularity estimates

This module formalizes the ordinary differential and integral inequalities on `[0, T]` that close
the a priori regularity estimates in Diogo A. Gomes, Edgard A. Pimentel, and Vardan Voskanyan,
*Regularity Theory for Mean-Field Game Systems* (2016), Sections 4.4.2, 4.4.3, and 9.2.2:

* `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_mul_add`: non-autonomous linear differential
  Grönwall inequality closing the `q = 1` case of Proposition 4.12 (printed p. 41).
* `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_of_le_one`: global-in-time bound for
  `y' ≤ C * y ^ a + D` with `0 ≤ a ≤ 1` (Proposition 4.12, printed p. 41).
* `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_mul_rpow` and
  `AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_one_add_mul_rpow`: single-step and
  iterated time-weighted differential inequalities closing Proposition 4.12 and Proposition 4.15
  in Proposition 4.17 (printed pp. 41–44).
* `AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_const_mul_rpow`: iterated constant-drift
  differential inequality closing Proposition 4.20 in Corollary 4.21 (printed pp. 44–46).
* `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_rpow_short_time`,
  `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_short_time`, and
  `AnalysisBase.TimeSpaces.le_of_integral_rpow_le_short_time`: short-time superlinear Bernoulli and
  Bihari differential and integral inequalities closing Proposition 9.11 in Theorem 9.12
  (printed pp. 87–89).
-/

open MeasureTheory Set
open scoped Topology

namespace AnalysisBase.TimeSpaces

/-- **Non-autonomous linear differential Grönwall inequality** closing the `q = 1, p = ∞` case of
Gomes–Pimentel–Voskanyan (2016), Proposition 4.12 (printed p. 41). If `w ≥ 0` is continuous on
`[0, T]` and `y` has derivative `y' t ≤ w t * y t + D` within `[0, T]`, then
`y t ≤ (y 0 + D * t) * exp (∫ s in 0..t, w s)` on `[0, T]`. -/
theorem le_of_hasDerivWithinAt_mul_add {y y' w : ℝ → ℝ} {T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ w t * y t + D) :
    ∀ t ∈ Icc 0 T, y t ≤ (y 0 + D * t) * Real.exp (∫ s in 0..t, w s) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  let W : ℝ → ℝ := fun t => ∫ s in 0..t, w s
  have hW_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt W (w t) (Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hw_cont.mono (uIcc_subset_Icc h0_mem ht)).intervalIntegrable)
      (hw_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hw_cont t ht)
  have hW_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ W t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s hs => hw_nonneg s ⟨hs.1, hs.2.trans ht.2⟩
  let Φ : ℝ → ℝ := fun t => Real.exp (-W t) * y t - D * t
  let Φ' : ℝ → ℝ := fun t => Real.exp (-W t) * (y' t - w t * y t) - D
  have hΦ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ (Φ' t) (Icc 0 T) t := by
    intro t ht
    have hd := ((hW_deriv t ht).neg.exp.mul (hy_deriv t ht)).sub
      ((hasDerivWithinAt_id t (Icc 0 T)).const_mul D)
    convert hd using 1
    · ext s
      simp [Φ]
    · dsimp [Φ']
      change Φ' t = Real.exp (-W t) * -w t * y t + Real.exp (-W t) * y' t - D * 1
      dsimp [Φ']
      ring
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := HasDerivWithinAt.continuousOn hΦ_deriv
  have hΦ'_nonpos : ∀ t ∈ Icc 0 T, Φ' t ≤ 0 := by
    intro t ht
    have hexp_pos : 0 ≤ Real.exp (-W t) := (Real.exp_pos _).le
    have hexp_le_one : Real.exp (-W t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hW_nonneg t ht))
    have hdiff_le : y' t - w t * y t ≤ D := by linarith [hy_le t ht]
    have hmul1 : Real.exp (-W t) * (y' t - w t * y t) ≤ Real.exp (-W t) * D :=
      mul_le_mul_of_nonneg_left hdiff_le hexp_pos
    have hmul2 : Real.exp (-W t) * D ≤ D := by
      simpa using mul_le_mul_of_nonneg_right hexp_le_one hD
    dsimp [Φ']
    linarith
  have hΦ_anti : AntitoneOn Φ (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hΦ_cont
      (fun x hx => (hΦ_deriv x (interior_subset hx)).mono interior_subset)
      (fun x hx => hΦ'_nonpos x (interior_subset hx))
  intro t ht
  have hle : Φ t ≤ Φ 0 := hΦ_anti h0_mem ht ht.1
  have hΦ0 : Φ 0 = y 0 := by simp [Φ, W]
  have hexp_mul : Real.exp (-W t) * y t ≤ y 0 + D * t := by
    dsimp [Φ] at hle
    linarith [hle, hΦ0]
  have hprod := mul_le_mul_of_nonneg_right hexp_mul (Real.exp_pos (W t)).le
  have hcancel : Real.exp (-W t) * y t * Real.exp (W t) = y t := by
    calc
      Real.exp (-W t) * y t * Real.exp (W t)
          = (Real.exp (-W t) * Real.exp (W t)) * y t := by ring
      _ = Real.exp (-W t + W t) * y t := by rw [← Real.exp_add]
      _ = y t := by simp
  linarith

section DifferentialInequalityHelpers

private lemma rpow_le_add_one_of_le_one {u a : ℝ}
    (hu : 0 ≤ u) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    u ^ a ≤ u + 1 := by
  by_cases hu1 : u ≤ 1
  · rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · simp
      linarith
    · linarith [Real.rpow_le_one hu hu1 ha_pos.le]
  · have hu1' : 1 < u := lt_of_not_ge hu1
    have hle := Real.rpow_le_rpow_of_exponent_le hu1'.le ha1
    rw [Real.rpow_one] at hle
    linarith

private lemma one_add_rpow_mul_rpow_le {B r s θ : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hs : 0 ≤ s) (hθ : 0 ≤ θ) :
    (1 + B ^ s) ^ θ * B ^ r ≤ 2 ^ θ * (1 + B ^ (r + θ * s)) := by
  have hBr_nonneg : 0 ≤ B ^ r := Real.rpow_nonneg hB r
  have hBs_nonneg : 0 ≤ B ^ s := Real.rpow_nonneg hB s
  have hBnext_nonneg : 0 ≤ B ^ (r + θ * s) := Real.rpow_nonneg hB (r + θ * s)
  by_cases hB1 : B ≤ 1
  · have hBr_le : B ^ r ≤ 1 := Real.rpow_le_one hB hB1 hr.le
    have h1Bs_le : 1 + B ^ s ≤ 2 := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp
        norm_num
      · linarith [Real.rpow_le_one hB hB1 hs_pos.le]
    have hpow_le : (1 + B ^ s) ^ θ ≤ 2 ^ θ :=
      Real.rpow_le_rpow (by positivity) h1Bs_le hθ
    calc
      (1 + B ^ s) ^ θ * B ^ r ≤ 2 ^ θ * 1 :=
        mul_le_mul hpow_le hBr_le hBr_nonneg (by positivity)
      _ ≤ 2 ^ θ * (1 + B ^ (r + θ * s)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hB1' : 1 < B := lt_of_not_ge hB1
    have hB_pos : 0 < B := zero_lt_one.trans hB1'
    have h1_le_Bs : 1 ≤ B ^ s := Real.one_le_rpow hB1'.le hs
    have hpow_le : (1 + B ^ s) ^ θ ≤ (2 * B ^ s) ^ θ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hθ
    rw [Real.mul_rpow zero_le_two hBs_nonneg, ← Real.rpow_mul hB, mul_comm s θ] at hpow_le
    calc
      (1 + B ^ s) ^ θ * B ^ r ≤ (2 ^ θ * B ^ (θ * s)) * B ^ r :=
        mul_le_mul_of_nonneg_right hpow_le hBr_nonneg
      _ = 2 ^ θ * (B ^ (θ * s) * B ^ r) := by ring
      _ = 2 ^ θ * B ^ (r + θ * s) := by rw [← Real.rpow_add hB_pos, add_comm]
      _ ≤ 2 ^ θ * (1 + B ^ (r + θ * s)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end DifferentialInequalityHelpers

/-- **Sublinear and linear differential inequality on `[0, T]`** closing the global-in-time regime
(`0 ≤ a ≤ 1`) of `y' ≤ C * y ^ a + D` for Gomes–Pimentel–Voskanyan (2016),
Proposition 4.12 (printed p. 41). -/
theorem le_of_hasDerivWithinAt_rpow_le_of_le_one {y y' : ℝ → ℝ} {T C D a : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ C * (y t) ^ a + D) :
    ∀ t ∈ Icc 0 T, y t ≤ (y 0 + (C + D) * t) * Real.exp (C * t) := by
  have hlin : ∀ t ∈ Icc 0 T, y' t ≤ C * y t + (C + D) := by
    intro t ht
    have hpow := mul_le_mul_of_nonneg_left
      (rpow_le_add_one_of_le_one (hy_nonneg t ht) ha0 ha1) hC
    linarith [hy_le t ht]
  have hbound := le_of_hasDerivWithinAt_mul_add hT (add_nonneg hC hD)
    continuousOn_const (fun _ _ => hC) hy_deriv hlin
  intro t ht
  simpa [mul_comm] using hbound t ht

/-- **Single-step time-weighted differential inequality** integrating Gomes–Pimentel–Voskanyan
(2016), Proposition 4.15 (printed p. 42) in Proposition 4.17 (printed p. 43), derived from
Proposition 4.12 (printed p. 41). -/
theorem le_of_hasDerivWithinAt_one_add_mul_rpow {y y₀ y' w : ℝ → ℝ} {T C M θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hw_int : IntegrableOn w (Icc 0 T)) (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hy₀_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y₀ t) (hy₀_le : ∀ t ∈ Icc 0 T, y₀ t ≤ M)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ C * (1 + w t * (y₀ t) ^ θ)) :
    ∀ τ ∈ Icc 0 T, y τ ≤ y 0 + C * τ + C * M ^ θ * ∫ t in 0..τ, w t := by
  intro τ hτ
  have hsub_set : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hw_τ : IntegrableOn w (Icc 0 τ) := hw_int.mono_set hsub_set
  let φ : ℝ → ℝ := fun t => C * (1 + w t * M ^ θ)
  have hconst_τ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 τ) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hφ_τ : IntegrableOn φ (Icc 0 τ) :=
    (hconst_τ.add (hw_τ.mul_const (M ^ θ))).const_mul C
  have hy_cont : ContinuousOn y (Icc 0 τ) :=
    (HasDerivWithinAt.continuousOn hy_deriv).mono hsub_set
  have hy_Ioi : ∀ t ∈ Ioo 0 τ, HasDerivWithinAt y (y' t) (Ioi t) t := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := ⟨ht.1.le, (ht.2.trans_le hτ.2).le⟩
    have hmem : Icc 0 T ∈ 𝓝[Ioi t] t :=
      nhdsWithin_le_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hτ.2))
    exact (hy_deriv t ht_Icc).mono_of_mem_nhdsWithin hmem
  have hφ_le : ∀ t ∈ Ioo 0 τ, y' t ≤ φ t := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := ⟨ht.1.le, (ht.2.trans_le hτ.2).le⟩
    have hrpow : (y₀ t) ^ θ ≤ M ^ θ :=
      Real.rpow_le_rpow (hy₀_nonneg t ht_Icc) (hy₀_le t ht_Icc) hθ
    have hmul : w t * (y₀ t) ^ θ ≤ w t * M ^ θ :=
      mul_le_mul_of_nonneg_left hrpow (hw_nonneg t ht_Icc)
    have hmulC : C * (1 + w t * (y₀ t) ^ θ) ≤ C * (1 + w t * M ^ θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    exact (hy_le t ht_Icc).trans hmulC
  have hdiff :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hτ.1 hy_cont hy_Ioi hφ_τ hφ_le
  have hw_ii : IntervalIntegrable w volume 0 τ :=
    (uIcc_of_le hτ.1 ▸ hw_τ).intervalIntegrable
  have hint_eq : (∫ t in 0..τ, φ t) = C * τ + C * M ^ θ * ∫ t in 0..τ, w t := by
    dsimp [φ]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hw_ii.mul_const (M ^ θ)),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
    simp only [sub_zero, smul_eq_mul, mul_one]
    ring
  linarith [hdiff, hint_eq]

/-- **Iterated time-weighted differential inequality** closing Gomes–Pimentel–Voskanyan (2016),
Proposition 4.12 (printed p. 41) and Proposition 4.15 (printed p. 42) in Proposition 4.17
(printed pp. 43–44). -/
theorem iterated_le_of_hasDerivWithinAt_one_add_mul_rpow {T θ : ℝ} {M C : ℕ → ℝ}
    (hT : 0 ≤ T) (hθ : 1 < θ) (hM : ∀ k, 0 ≤ M k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    ∃ K ≥ 0, ∀ (y y' : ℕ → ℝ → ℝ) (w : ℝ → ℝ),
      IntegrableOn w (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 ≤ w t) →
      (∀ k < n, ∀ t ∈ Icc 0 T, 0 ≤ y k t) →
      (∀ t ∈ Icc 0 T, y 0 t ≤ M 0) →
      (∀ k < n, y (k + 1) 0 ≤ M (k + 1)) →
      (∀ k < n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y (k + 1)) (y' (k + 1) t) (Icc 0 T) t) →
      (∀ k < n, ∀ t ∈ Icc 0 T, y' (k + 1) t ≤ C k * (1 + w t * (y k t) ^ θ)) →
      ∀ τ ∈ Icc 0 T,
        y n τ ≤ K * (1 + (∫ t in 0..T, w t) ^ ((θ ^ n - 1) / (θ - 1))) := by
  have hθ_pos : 0 ≤ θ := by linarith
  have hθ1_pos : 0 < θ - 1 := sub_pos.mpr hθ
  induction n with
  | zero =>
    refine ⟨M 0, hM 0, ?_⟩
    intro y _y' w _hw_int _hw_nonneg _hy_nonneg hy0 _hy_init _hy_deriv _hy_le τ hτ
    simp only [pow_zero, sub_self, zero_div, Real.rpow_zero]
    linarith [hy0 τ hτ, hM 0]
  | succ n ih =>
    obtain ⟨Kn, hKn, hKn_bound⟩ := ih
    have hMn1 : 0 ≤ M (n + 1) := hM (n + 1)
    have hCn : 0 ≤ C n := hC n
    let Knext : ℝ := M (n + 1) + C n * T + C n * (2 * Kn) ^ θ
    have hKnext : 0 ≤ Knext := by
      dsimp [Knext]
      positivity
    refine ⟨Knext, hKnext, ?_⟩
    intro y y' w hw_int hw_nonneg hy_nonneg hy0 hy_init hy_deriv hy_le τ hτ
    let I : ℝ := ∫ t in 0..T, w t
    let sn : ℝ := (θ ^ n - 1) / (θ - 1)
    let snext : ℝ := (θ ^ (n + 1) - 1) / (θ - 1)
    have hI_nonneg : 0 ≤ I :=
      intervalIntegral.integral_nonneg hT fun t ht => hw_nonneg t ht
    have hIsn_nonneg : 0 ≤ I ^ sn := Real.rpow_nonneg hI_nonneg sn
    have hθn_ge : 1 ≤ θ ^ n := one_le_pow₀ hθ.le
    have hsn_nonneg : 0 ≤ sn := div_nonneg (sub_nonneg.mpr hθn_ge) hθ1_pos.le
    have hsnext_eq : 1 + θ * sn = snext := by
      dsimp [sn, snext]
      field_simp [hθ1_pos.ne']
      ring
    have hyn_le : ∀ t ∈ Icc 0 T, y n t ≤ Kn * (1 + I ^ sn) :=
      hKn_bound y y' w hw_int hw_nonneg
        (fun k hk => hy_nonneg k (Nat.lt_succ_of_lt hk))
        hy0
        (fun k hk => hy_init k (Nat.lt_succ_of_lt hk))
        (fun k hk => hy_deriv k (Nat.lt_succ_of_lt hk))
        (fun k hk => hy_le k (Nat.lt_succ_of_lt hk))
    have hstep := le_of_hasDerivWithinAt_one_add_mul_rpow hCn hθ_pos hw_int hw_nonneg
      (hy_nonneg n (Nat.lt_succ_self n)) hyn_le
      (hy_deriv n (Nat.lt_succ_self n)) (hy_le n (Nat.lt_succ_self n)) τ hτ
    have hint_le : (∫ t in 0..τ, w t) ≤ I := by
      have hw_left : IntervalIntegrable w volume 0 τ :=
        (uIcc_of_le hτ.1 ▸ hw_int.mono_set (Icc_subset_Icc_right hτ.2)).intervalIntegrable
      have hw_right : IntervalIntegrable w volume τ T :=
        (uIcc_of_le hτ.2 ▸ hw_int.mono_set (Icc_subset_Icc_left hτ.1)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hw_left hw_right
      have hrem_nonneg : 0 ≤ ∫ t in τ..T, w t :=
        intervalIntegral.integral_nonneg hτ.2 fun t ht => hw_nonneg t ⟨hτ.1.trans ht.1, ht.2⟩
      dsimp [I]
      linarith
    have halg := one_add_rpow_mul_rpow_le hI_nonneg zero_lt_one hsn_nonneg hθ_pos
    rw [Real.rpow_one, hsnext_eq] at halg
    have hInext_nonneg : 0 ≤ I ^ snext := Real.rpow_nonneg hI_nonneg snext
    have hinit_le : y (n + 1) 0 ≤ M (n + 1) := hy_init n (Nat.lt_succ_self n)
    have hτ_le : C n * τ ≤ C n * T := mul_le_mul_of_nonneg_left hτ.2 hCn
    have hterm_le :
        C n * (Kn * (1 + I ^ sn)) ^ θ * (∫ t in 0..τ, w t) ≤
          C n * (2 * Kn) ^ θ * (1 + I ^ snext) := by
      have h1 :
          C n * (Kn * (1 + I ^ sn)) ^ θ * (∫ t in 0..τ, w t) ≤
            C n * (Kn * (1 + I ^ sn)) ^ θ * I :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      have h2 :
          C n * (Kn * (1 + I ^ sn)) ^ θ * I =
            C n * Kn ^ θ * ((1 + I ^ sn) ^ θ * I) := by
        rw [Real.mul_rpow hKn (by positivity)]
        ring
      have h3 :
          C n * Kn ^ θ * ((1 + I ^ sn) ^ θ * I) ≤
            C n * Kn ^ θ * (2 ^ θ * (1 + I ^ snext)) :=
        mul_le_mul_of_nonneg_left halg (by positivity)
      have h4 :
          C n * Kn ^ θ * (2 ^ θ * (1 + I ^ snext)) =
            C n * (2 * Kn) ^ θ * (1 + I ^ snext) := by
        rw [Real.mul_rpow zero_le_two hKn]
        ring
      linarith
    have hbase_le :
        M (n + 1) + C n * T ≤ (M (n + 1) + C n * T) * (1 + I ^ snext) := by
      have hnonneg : 0 ≤ M (n + 1) + C n * T := add_nonneg hMn1 (mul_nonneg hCn hT)
      nlinarith
    dsimp [Knext, I, snext] at *
    linarith

/-- **Iterated constant-drift differential inequality** closing Gomes–Pimentel–Voskanyan (2016),
Proposition 4.20 (eq. (4.29), printed p. 44) in Corollary 4.21 (printed pp. 45–46). -/
theorem iterated_le_of_hasDerivWithinAt_const_mul_rpow {T r θ : ℝ} {M C : ℕ → ℝ}
    (hT : 0 ≤ T) (hr : 0 < r) (hθ : 1 < θ)
    (hM : ∀ k, 0 ≤ M k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    ∃ K ≥ 0, ∀ (y y' : ℕ → ℝ → ℝ) (B : ℝ),
      0 ≤ B →
      (∀ k < n, ∀ t ∈ Icc 0 T, 0 ≤ y k t) →
      (∀ t ∈ Icc 0 T, y 0 t ≤ M 0) →
      (∀ k < n, y (k + 1) 0 ≤ M (k + 1)) →
      (∀ k < n, ∀ t ∈ Icc 0 T, HasDerivWithinAt (y (k + 1)) (y' (k + 1) t) (Icc 0 T) t) →
      (∀ k < n, ∀ t ∈ Icc 0 T, y' (k + 1) t ≤ C k + C k * B ^ r * (y k t) ^ θ) →
      ∀ τ ∈ Icc 0 T, y n τ ≤ K * (1 + B ^ (r * ((θ ^ n - 1) / (θ - 1)))) := by
  have hθ_pos : 0 ≤ θ := by linarith
  have hθ1_pos : 0 < θ - 1 := sub_pos.mpr hθ
  induction n with
  | zero =>
    refine ⟨M 0, hM 0, ?_⟩
    intro y _y' B _hB _hy_nonneg hy0 _hy_init _hy_deriv _hy_le τ hτ
    simp only [pow_zero, sub_self, zero_div, mul_zero, Real.rpow_zero]
    linarith [hy0 τ hτ, hM 0]
  | succ n ih =>
    obtain ⟨Kn, hKn, hKn_bound⟩ := ih
    have hMn1 : 0 ≤ M (n + 1) := hM (n + 1)
    have hCn : 0 ≤ C n := hC n
    let Knext : ℝ := M (n + 1) + C n * T + C n * T * (2 * Kn) ^ θ
    have hKnext : 0 ≤ Knext := by
      dsimp [Knext]
      positivity
    refine ⟨Knext, hKnext, ?_⟩
    intro y y' B hB hy_nonneg hy0 hy_init hy_deriv hy_le τ hτ
    let rn : ℝ := r * ((θ ^ n - 1) / (θ - 1))
    let rnext : ℝ := r * ((θ ^ (n + 1) - 1) / (θ - 1))
    have hBrn_nonneg : 0 ≤ B ^ rn := Real.rpow_nonneg hB rn
    have hθn_ge : 1 ≤ θ ^ n := one_le_pow₀ hθ.le
    have hrn_nonneg : 0 ≤ rn :=
      mul_nonneg hr.le (div_nonneg (sub_nonneg.mpr hθn_ge) hθ1_pos.le)
    have hrnext_eq : r + θ * rn = rnext := by
      dsimp [rn, rnext]
      field_simp [hθ1_pos.ne']
      ring
    have hyn_le : ∀ t ∈ Icc 0 T, y n t ≤ Kn * (1 + B ^ rn) :=
      hKn_bound y y' B hB
        (fun k hk => hy_nonneg k (Nat.lt_succ_of_lt hk))
        hy0
        (fun k hk => hy_init k (Nat.lt_succ_of_lt hk))
        (fun k hk => hy_deriv k (Nat.lt_succ_of_lt hk))
        (fun k hk => hy_le k (Nat.lt_succ_of_lt hk))
    have hw_int : IntegrableOn (fun _ : ℝ => B ^ r) (Icc 0 T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hstep := le_of_hasDerivWithinAt_one_add_mul_rpow hCn hθ_pos hw_int
      (fun _ _ => Real.rpow_nonneg hB r)
      (hy_nonneg n (Nat.lt_succ_self n)) hyn_le
      (hy_deriv n (Nat.lt_succ_self n))
      (fun t ht => by
        have h := hy_le n (Nat.lt_succ_self n) t ht
        linarith)
      τ hτ
    have hint_eq : (∫ _t in 0..τ, B ^ r) = τ * B ^ r := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hint_eq] at hstep
    have halg := one_add_rpow_mul_rpow_le hB hr hrn_nonneg hθ_pos
    rw [hrnext_eq] at halg
    have hBrnext_nonneg : 0 ≤ B ^ rnext := Real.rpow_nonneg hB rnext
    have hinit_le : y (n + 1) 0 ≤ M (n + 1) := hy_init n (Nat.lt_succ_self n)
    have hτ_le : C n * τ ≤ C n * T := mul_le_mul_of_nonneg_left hτ.2 hCn
    have hterm_le :
        C n * (Kn * (1 + B ^ rn)) ^ θ * (τ * B ^ r) ≤
          C n * T * (2 * Kn) ^ θ * (1 + B ^ rnext) := by
      have h1 :
          C n * (Kn * (1 + B ^ rn)) ^ θ * (τ * B ^ r) ≤
            C n * (Kn * (1 + B ^ rn)) ^ θ * (T * B ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hτ.2 (Real.rpow_nonneg hB r)
      have h2 :
          C n * (Kn * (1 + B ^ rn)) ^ θ * (T * B ^ r) =
            C n * T * Kn ^ θ * ((1 + B ^ rn) ^ θ * B ^ r) := by
        rw [Real.mul_rpow hKn (by positivity)]
        ring
      have h3 :
          C n * T * Kn ^ θ * ((1 + B ^ rn) ^ θ * B ^ r) ≤
            C n * T * Kn ^ θ * (2 ^ θ * (1 + B ^ rnext)) :=
        mul_le_mul_of_nonneg_left halg (by positivity)
      have h4 :
          C n * T * Kn ^ θ * (2 ^ θ * (1 + B ^ rnext)) =
            C n * T * (2 * Kn) ^ θ * (1 + B ^ rnext) := by
        rw [Real.mul_rpow zero_le_two hKn]
        ring
      linarith
    have hbase_le :
        M (n + 1) + C n * T ≤ (M (n + 1) + C n * T) * (1 + B ^ rnext) := by
      have hnonneg : 0 ≤ M (n + 1) + C n * T := add_nonneg hMn1 (mul_nonneg hCn hT)
      nlinarith
    dsimp [Knext, rnext] at *
    linarith

/-- **Short-time superlinear Bernoulli/Bihari inequality** closing eq. (9.9) in
Gomes–Pimentel–Voskanyan (2016), Theorem 9.12 (printed p. 89), derived from Proposition 9.11
(printed p. 87). -/
theorem le_of_hasDerivWithinAt_one_add_rpow_short_time {H H' : ℝ → ℝ} {T C β : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hβ : 1 < β)
    (hH_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ H t)
    (hH_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (H' t) (Icc 0 T) t)
    (hH_le : ∀ t ∈ Icc 0 T, H' t ≤ C * (1 + H t) ^ β) :
    let t₁ := (1 + H 0) ^ (1 - β) / ((β - 1) * C)
    0 < t₁ ∧ ∀ t ∈ Icc 0 T, t < t₁ →
      1 + H t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1))) := by
  intro t₁
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h1H0_pos : 0 < 1 + H 0 := by linarith [hH_nonneg 0 h0_mem]
  have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ
  have hβC_pos : 0 < (β - 1) * C := mul_pos hβ1_pos hC
  have ht₁_pos : 0 < t₁ := div_pos (Real.rpow_pos_of_pos h1H0_pos (1 - β)) hβC_pos
  refine ⟨ht₁_pos, ?_⟩
  let Φ : ℝ → ℝ := fun t => (1 + H t) ^ (1 - β) + (β - 1) * C * t
  let Φ' : ℝ → ℝ := fun t => (1 - β) * (1 + H t) ^ (-β) * H' t + (β - 1) * C
  have hΦ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Φ (Φ' t) (Icc 0 T) t := by
    intro t ht
    have h1H_pos : 0 < 1 + H t := by linarith [hH_nonneg t ht]
    have hd1 := ((hH_deriv t ht).const_add 1).rpow_const (p := 1 - β) (Or.inl h1H_pos.ne')
    have hd2 := (hasDerivWithinAt_id t (Icc 0 T)).const_mul ((β - 1) * C)
    convert hd1.add hd2 using 1
    · ext s
      simp [Φ]
    · dsimp [Φ']
      rw [show 1 - β - 1 = -β by ring]
      ring
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := HasDerivWithinAt.continuousOn hΦ_deriv
  have hΦ'_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ Φ' t := by
    intro t ht
    have h1H_pos : 0 < 1 + H t := by linarith [hH_nonneg t ht]
    have hcoef_nonpos : (1 - β) * (1 + H t) ^ (-β) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos h1H_pos (-β)).le
    have hmul := mul_le_mul_of_nonpos_left (hH_le t ht) hcoef_nonpos
    have hcancel :
        (1 - β) * (1 + H t) ^ (-β) * (C * (1 + H t) ^ β) = -((β - 1) * C) := by
      calc
        (1 - β) * (1 + H t) ^ (-β) * (C * (1 + H t) ^ β)
            = (1 - β) * C * ((1 + H t) ^ (-β) * (1 + H t) ^ β) := by ring
        _ = (1 - β) * C * (1 + H t) ^ (-β + β) := by rw [← Real.rpow_add h1H_pos]
        _ = -((β - 1) * C) := by simp; ring
    dsimp [Φ']
    linarith
  have hΦ_mono : MonotoneOn Φ (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hΦ_cont
      (fun x hx => (hΦ_deriv x (interior_subset hx)).mono interior_subset)
      (fun x hx => hΦ'_nonneg x (interior_subset hx))
  intro t ht ht_lt
  have h1H_pos : 0 < 1 + H t := by linarith [hH_nonneg t ht]
  have hle0 : Φ 0 ≤ Φ t := hΦ_mono h0_mem ht ht.1
  have ht₁_eq : (1 + H 0) ^ (1 - β) = (β - 1) * C * t₁ := by
    dsimp [t₁]
    field_simp [hβC_pos.ne']
  let u : ℝ := (β - 1) * C * (t₁ - t)
  have hsub_pos : 0 < t₁ - t := sub_pos.mpr ht_lt
  have hu_pos : 0 < u := mul_pos hβC_pos hsub_pos
  have hu_le : u ≤ (1 + H t) ^ (1 - β) := by
    dsimp [Φ, u] at hle0 ⊢
    linarith [hle0, ht₁_eq]
  rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg h1H_pos.le] at hu_le
  have hinv_le : (1 + H t) ^ (β - 1) ≤ 1 / u := by
    have hpow_pos : 0 < (1 + H t) ^ (β - 1) := Real.rpow_pos_of_pos h1H_pos (β - 1)
    have hmul1 : u * (1 + H t) ^ (β - 1) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hu_le hpow_pos.le
      rwa [inv_mul_cancel₀ hpow_pos.ne'] at h
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (one_div_pos.mpr hu_pos).le
    have hl : 1 / u * (u * (1 + H t) ^ (β - 1)) = (1 + H t) ^ (β - 1) := by
      field_simp [hu_pos.ne']
    linarith
  let p : ℝ := 1 / (β - 1)
  have hp_pos : 0 < p := one_div_pos.mpr hβ1_pos
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg h1H_pos.le (β - 1)) hinv_le hp_pos.le
  have hlhs : ((1 + H t) ^ (β - 1)) ^ p = 1 + H t := by
    rw [← Real.rpow_mul h1H_pos.le]
    dsimp [p]
    rw [mul_one_div_cancel hβ1_pos.ne', Real.rpow_one]
  have hrhs : (1 / u) ^ p = 1 / (((β - 1) * C) ^ p * (t₁ - t) ^ p) := by
    rw [one_div, Real.inv_rpow hu_pos.le p, ← one_div]
    dsimp [u]
    rw [Real.mul_rpow hβC_pos.le hsub_pos.le]
  rwa [hlhs, hrhs] at hrpow

/-- **Short-time superlinear differential inequality `y' ≤ C * y ^ a + C`** (`1 < a`) on `[0, T]`,
giving the finite-time blow-up barrier from Gomes–Pimentel–Voskanyan (2016), Section 9.2.2
(Proposition 9.11 and Theorem 9.12, printed pp. 87–89). -/
theorem le_of_hasDerivWithinAt_rpow_le_short_time {y y' : ℝ → ℝ} {T C a : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (ha : 1 < a)
    (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t)
    (hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hy_le : ∀ t ∈ Icc 0 T, y' t ≤ C * (y t) ^ a + C) :
    let t₁ := (1 + y 0) ^ (1 - a) / ((a - 1) * C)
    0 < t₁ ∧ ∀ t ∈ Icc 0 T, t < t₁ →
      y t ≤ 1 / (((a - 1) * C) ^ (1 / (a - 1)) * (t₁ - t) ^ (1 / (a - 1))) - 1 := by
  have h1add : ∀ t ∈ Icc 0 T, y' t ≤ C * (1 + y t) ^ a := by
    intro t ht
    have hsup := Real.add_rpow_le_rpow_add zero_le_one (hy_nonneg t ht) ha.le
    rw [Real.one_rpow] at hsup
    have hmul := mul_le_mul_of_nonneg_left hsup hC.le
    linarith [hy_le t ht]
  obtain ⟨ht₁_pos, hbound⟩ :=
    le_of_hasDerivWithinAt_one_add_rpow_short_time hT hC ha hy_nonneg hy_deriv h1add
  refine ⟨ht₁_pos, ?_⟩
  intro t ht ht_lt
  linarith [hbound t ht ht_lt]

/-- **Short-time superlinear integral Bihari inequality** closing
Gomes–Pimentel–Voskanyan (2016), Proposition 9.11 (printed p. 87) in Theorem 9.12
(eqs. (9.8)–(9.9), printed pp. 88–89). -/
theorem le_of_integral_rpow_le_short_time {h : ℝ → ℝ} {T C β : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hβ : 1 < β)
    (hh_cont : ContinuousOn h (Icc 0 T)) (hh_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ h t)
    (hh_le : ∀ t ∈ Icc 0 T, h t ≤ C + C * ∫ s in 0..t, (h s) ^ β) :
    let t₁ := 1 / ((β - 1) * C ^ β)
    0 < t₁ ∧ ∀ t ∈ Icc 0 T, t < t₁ →
      h t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1))) := by
  intro t₁
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ
  have hCβ_pos : 0 < C ^ β := Real.rpow_pos_of_pos hC β
  let φ : ℝ → ℝ := fun s => (h s) ^ β
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    hh_cont.rpow_const fun _ _ => Or.inr hβ_pos.le
  let H : ℝ → ℝ := fun t => ∫ s in 0..t, φ s
  have hH_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ H t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s hs =>
      Real.rpow_nonneg (hh_nonneg s ⟨hs.1, hs.2.trans ht.2⟩) β
  have hH_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (φ t) (Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hφ_cont.mono (uIcc_subset_Icc h0_mem ht)).intervalIntegrable)
      (hφ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hφ_cont t ht)
  have hH_le : ∀ t ∈ Icc 0 T, φ t ≤ C ^ β * (1 + H t) ^ β := by
    intro t ht
    have hht_le : h t ≤ C * (1 + H t) := by
      dsimp [H, φ]
      linarith [hh_le t ht]
    calc
      φ t = (h t) ^ β := rfl
      _ ≤ (C * (1 + H t)) ^ β := Real.rpow_le_rpow (hh_nonneg t ht) hht_le hβ_pos.le
      _ = C ^ β * (1 + H t) ^ β := Real.mul_rpow hC.le (by linarith [hH_nonneg t ht])
  have hH0 : H 0 = 0 := by simp [H]
  obtain ⟨ht₁'_pos, hH_bound⟩ :=
    le_of_hasDerivWithinAt_one_add_rpow_short_time hT hCβ_pos hβ hH_nonneg hH_deriv hH_le
  have ht₁_eq : (1 + H 0) ^ (1 - β) / ((β - 1) * C ^ β) = t₁ := by
    simp [hH0, t₁]
  rw [ht₁_eq] at ht₁'_pos hH_bound
  refine ⟨ht₁'_pos, ?_⟩
  intro t ht ht_lt
  have hsub_pos : 0 < t₁ - t := sub_pos.mpr ht_lt
  let p : ℝ := 1 / (β - 1)
  have h1H_le := hH_bound t ht ht_lt
  have hmulC := mul_le_mul_of_nonneg_left h1H_le hC.le
  have hht_le : h t ≤ C * (1 + H t) := by
    dsimp [H, φ]
    linarith [hh_le t ht]
  have hCpow : ((β - 1) * C ^ β) ^ p = C * ((β - 1) * C) ^ p := by
    have hexp : β * p = 1 + p := by
      dsimp [p]
      field_simp [hβ1_pos.ne']
      ring
    calc
      ((β - 1) * C ^ β) ^ p = (β - 1) ^ p * (C ^ β) ^ p :=
        Real.mul_rpow hβ1_pos.le hCβ_pos.le
      _ = (β - 1) ^ p * C ^ (β * p) := by rw [← Real.rpow_mul hC.le]
      _ = (β - 1) ^ p * (C ^ (1 : ℝ) * C ^ p) := by rw [hexp, Real.rpow_add hC]
      _ = C * ((β - 1) ^ p * C ^ p) := by rw [Real.rpow_one]; ring
      _ = C * ((β - 1) * C) ^ p := by rw [← Real.mul_rpow hβ1_pos.le hC.le]
  have hsimp :
      C * (1 / (((β - 1) * C ^ β) ^ p * (t₁ - t) ^ p)) =
        1 / (((β - 1) * C) ^ p * (t₁ - t) ^ p) := by
    rw [hCpow]
    have hden1 : ((β - 1) * C) ^ p ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hβ1_pos hC) p).ne'
    have hden2 : (t₁ - t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hsub_pos p).ne'
    have hC_ne : C ≠ 0 := hC.ne'
    field_simp [hC_ne, hden1, hden2]
  dsimp [p] at hsimp
  exact hht_le.trans (hmulC.trans_eq hsimp)

end AnalysisBase.TimeSpaces
