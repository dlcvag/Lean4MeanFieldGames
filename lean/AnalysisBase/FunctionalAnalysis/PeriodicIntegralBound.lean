/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Quantitative Ergodic Bound for Nonnegative Periodic Functions

This module formalizes Lemma 6.24 (`lem:class-ineq`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-convextorus.tex`,
lines 1308–1313, proof lines 1320–1328), together with its general-period `T > 0`
counterpart.

## Main results

* `AnalysisBase.FunctionalAnalysis.periodic_intervalIntegral_sub_mean_abs_le`:
  For a continuous, nonnegative `T`-periodic function `f : ℝ → ℝ` (`T > 0`) and `L > 0`,
  `|(∫ y in 0..L, f y) - (L / T) * ∫ y in 0..T, f y| ≤ ∫ y in 0..T, f y`.
* `AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le`:
  The period-one specialization (`T = 1`) stated in Lemma 6.24 (`lem:class-ineq`).
-/

namespace AnalysisBase.FunctionalAnalysis

open MeasureTheory intervalIntegral

/-- General-period (`T > 0`) version of **Lemma 6.24** (`lem:class-ineq`, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-convextorus.tex`,
lines 1308–1313, proof lines 1320–1328):

For a continuous, nonnegative, `T`-periodic function `f : ℝ → ℝ` with `T > 0` and any `L > 0`,
the integral of `f` over `[0, L]` differs from `(L / T)` times the integral over `[0, T]` by
at most the integral over `[0, T]`. -/
theorem periodic_intervalIntegral_sub_mean_abs_le
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hf_nonneg : ∀ x, 0 ≤ f x) {L : ℝ} (hL : 0 < L) :
    |(∫ y in (0 : ℝ)..L, f y) - (L / T) * ∫ y in (0 : ℝ)..T, f y| ≤ ∫ y in (0 : ℝ)..T, f y := by
  have _ : 0 < L := hL
  have h_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    hf_cont.intervalIntegrable a b
  set m : ℤ := ⌊L / T⌋
  have hm_le : (m : ℝ) ≤ L / T := Int.floor_le (L / T)
  have hlt_m1 : L / T < (m : ℝ) + 1 := Int.lt_floor_add_one (L / T)
  have hmT_le : (m : ℝ) * T ≤ L := (le_div_iff₀ hT).mp hm_le
  have hL_le : L ≤ (m : ℝ) * T + T := by
    have h1 : L < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt_m1
    linarith
  -- Step 1: Split [0, L] at m * T = m • T.
  have hsplit : (∫ y in (0 : ℝ)..L, f y) =
      (∫ y in (0 : ℝ)..(m : ℝ) * T, f y) + ∫ y in ((m : ℝ) * T)..L, f y :=
    (integral_add_adjacent_intervals (h_int 0 ((m : ℝ) * T)) (h_int ((m : ℝ) * T) L)).symm
  -- Step 2: Periodicity gives ∫_0^{m*T} f = m * ∫_0^T f.
  have hper_m : (∫ y in (0 : ℝ)..(m : ℝ) * T, f y) = (m : ℝ) * ∫ y in (0 : ℝ)..T, f y := by
    have h := hf_per.intervalIntegral_add_zsmul_eq m 0 h_int
    simpa [zsmul_eq_mul] using h
  -- Rewrite the difference as A - B where A = ∫_{m*T}^L f and B = (L/T - m) * ∫_0^T f.
  have hrew : (∫ y in (0 : ℝ)..L, f y) - (L / T) * ∫ y in (0 : ℝ)..T, f y =
      (∫ y in ((m : ℝ) * T)..L, f y) - (L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y := by
    rw [hsplit, hper_m]
    ring
  -- Step 3: Both A and B are nonnegative, so |A - B| ≤ max A B.
  have hI_nonneg : 0 ≤ ∫ y in (0 : ℝ)..T, f y :=
    integral_nonneg hT.le (fun x _ => hf_nonneg x)
  have hA_nonneg : 0 ≤ ∫ y in ((m : ℝ) * T)..L, f y :=
    integral_nonneg hmT_le (fun x _ => hf_nonneg x)
  have hB_nonneg : 0 ≤ (L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y :=
    mul_nonneg (sub_nonneg.mpr hm_le) hI_nonneg
  have h_abs_le_max :
      |(∫ y in ((m : ℝ) * T)..L, f y) - (L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y| ≤
        max (∫ y in ((m : ℝ) * T)..L, f y)
          ((L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y) := by
    rw [abs_le]
    constructor
    · have : (L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y ≤
          max (∫ y in ((m : ℝ) * T)..L, f y)
            ((L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y) := le_max_right _ _
      linarith
    · have : (∫ y in ((m : ℝ) * T)..L, f y) ≤
          max (∫ y in ((m : ℝ) * T)..L, f y)
            ((L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y) := le_max_left _ _
      linarith
  -- Step 4: Both A and B are at most ∫_0^T f.
  have hB_le : (L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y ≤ ∫ y in (0 : ℝ)..T, f y := by
    calc (L / T - (m : ℝ)) * ∫ y in (0 : ℝ)..T, f y
        ≤ 1 * ∫ y in (0 : ℝ)..T, f y :=
          mul_le_mul_of_nonneg_right (by linarith) hI_nonneg
      _ = ∫ y in (0 : ℝ)..T, f y := one_mul _
  have hA_le : (∫ y in ((m : ℝ) * T)..L, f y) ≤ ∫ y in (0 : ℝ)..T, f y := by
    have htail_nonneg : 0 ≤ ∫ y in L..((m : ℝ) * T + T), f y :=
      integral_nonneg hL_le (fun x _ => hf_nonneg x)
    have hsum : (∫ y in ((m : ℝ) * T)..L, f y) + ∫ y in L..((m : ℝ) * T + T), f y =
        ∫ y in ((m : ℝ) * T)..((m : ℝ) * T + T), f y :=
      integral_add_adjacent_intervals (h_int _ _) (h_int _ _)
    have hshift : (∫ y in ((m : ℝ) * T)..((m : ℝ) * T + T), f y) =
        ∫ y in (0 : ℝ)..T, f y := by
      simpa using hf_per.intervalIntegral_add_eq ((m : ℝ) * T) 0
    linarith
  rw [hrew]
  exact le_trans h_abs_le_max (max_le hA_le hB_le)

/-- **Lemma 6.24** (`lem:class-ineq`, Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-convextorus.tex`, lines 1308–1313, proof lines 1320–1328):

If `f : ℝ → ℝ` is continuous, nonnegative, and `1`-periodic (representing `f ∈ C(𝕋, [0, ∞))`),
and `L > 0`, then
`|(∫ y in 0..L, f y) - L * ∫ y in 0..1, f y| ≤ ∫ y in 0..1, f y`. -/
theorem periodic_one_intervalIntegral_sub_mean_abs_le
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f 1)
    (hf_nonneg : ∀ x, 0 ≤ f x) {L : ℝ} (hL : 0 < L) :
    |(∫ y in (0 : ℝ)..L, f y) - L * ∫ y in (0 : ℝ)..1, f y| ≤ ∫ y in (0 : ℝ)..1, f y := by
  simpa using periodic_intervalIntegral_sub_mean_abs_le zero_lt_one hf_cont hf_per hf_nonneg hL

end AnalysisBase.FunctionalAnalysis
