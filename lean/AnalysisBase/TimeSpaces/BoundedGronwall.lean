/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Sharp Grönwall inequalities for bounded integrable functions

For a function `φ` that is integrable and bounded above on `(0, T]`, with no continuity or
measurability beyond integrability, the integral inequality
`φ t ≤ C₀ + K ∫_{(0,t]} φ` gives the sharp bound `φ t ≤ C₀ e^{K t}`, and its time-reversed form
`φ t ≤ C₀ + K ∫_{(t,T]} φ` gives `φ t ≤ C₀ e^{K (T - t)}`.

* `AnalysisBase.TimeSpaces.gronwall_bounded_forward`: the forward inequality.
* `AnalysisBase.TimeSpaces.gronwall_bounded_backward`: the backward inequality, by the reflection
  `t ↦ T - t`.

The forward proof iterates the inequality `N` times, which gives
`φ t ≤ C₀ ∑_{k<N} (K t)^k / k! + M (K t)^N / N!`, and lets `N → ∞`; the boundedness of `φ` bounds
the remainder. Mathlib's `gronwallBound` lemmas need a derivative at every point, and the
continuous version of this library (`AnalysisBase.TimeSpaces.gronwall_integral_le`) needs
continuity, so neither applies. The argument is adapted from the author's formalization of a paper
on extragradient methods for mean field games.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace AnalysisBase.TimeSpaces

/-- The integral of `(K s)^k / k!` over `(0, t]`, multiplied by `K`. -/
private lemma mul_integral_pow_div_factorial (K t : ℝ) (k : ℕ) :
    K * ∫ s in (0 : ℝ)..t, (K * s) ^ k / (k.factorial : ℝ) =
      (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h1 : (fun s : ℝ => (K * s) ^ k / (k.factorial : ℝ)) =
      fun s : ℝ => (K ^ k / (k.factorial : ℝ)) * s ^ k := by
    ext s; rw [mul_pow]; ring
  rw [h1, intervalIntegral.integral_const_mul, integral_pow]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
  field_simp [Nat.factorial_ne_zero k]
  push_cast
  ring

/-- **Forward Grönwall inequality for bounded integrable functions.** If `φ` is integrable on
`(0, T]` and bounded above by `M` on `[0, T]`, and `φ t ≤ C₀ + K ∫_{(0,t]} φ` for all
`t ∈ [0, T]`, with `C₀, K ≥ 0`, then `φ t ≤ C₀ e^{K t}` for all `t ∈ [0, T]`. No continuity of
`φ` is assumed. -/
theorem gronwall_bounded_forward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hφ_int : IntegrableOn φ (Ioc 0 T)) (hφ_le_M : ∀ t ∈ Icc 0 T, φ t ≤ M)
    (hφ_rec : ∀ t ∈ Icc 0 T, φ t ≤ C₀ + K * ∫ s in Ioc 0 t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ C₀ * Real.exp (K * t) := by
  have hiter : ∀ N : ℕ, ∀ t ∈ Icc 0 T,
      φ t ≤ C₀ * (∑ k ∈ Finset.range N, (K * t) ^ k / (k.factorial : ℝ)) +
        M * ((K * t) ^ N / (N.factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      intro t ht
      simpa using hφ_le_M t ht
    | succ N ih =>
      intro t ht
      have hpow_cont (k : ℕ) :
          Continuous (fun s : ℝ => (K * s) ^ k / (k.factorial : ℝ)) :=
        ((continuous_const.mul continuous_id).pow k).div_const _
      have hpow_int (k : ℕ) :
          IntervalIntegrable (fun s : ℝ => (K * s) ^ k / (k.factorial : ℝ)) volume 0 t :=
        (hpow_cont k).intervalIntegrable _ _
      have hsum_int : IntervalIntegrable
          (fun s : ℝ => C₀ * (∑ k ∈ Finset.range N, (K * s) ^ k / (k.factorial : ℝ))) volume 0 t :=
        (continuous_const.mul
          (continuous_finsetSum _ fun k _ => hpow_cont k)).intervalIntegrable _ _
      have hlast_int : IntervalIntegrable
          (fun s : ℝ => M * ((K * s) ^ N / (N.factorial : ℝ))) volume 0 t :=
        (hpow_int N).const_mul M
      have hφ_ii : IntervalIntegrable φ volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
          (hφ_int.mono_set (Ioc_subset_Ioc_right ht.2))
      have hmono : ∫ s in (0 : ℝ)..t, φ s ≤ ∫ s in (0 : ℝ)..t,
          (C₀ * (∑ k ∈ Finset.range N, (K * s) ^ k / (k.factorial : ℝ)) +
            M * ((K * s) ^ N / (N.factorial : ℝ))) :=
        intervalIntegral.integral_mono_on ht.1 hφ_ii (hsum_int.add hlast_int) fun s hs =>
          ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hint : ∫ s in (0 : ℝ)..t, (C₀ * (∑ k ∈ Finset.range N,
            (K * s) ^ k / (k.factorial : ℝ)) + M * ((K * s) ^ N / (N.factorial : ℝ))) =
          C₀ * (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..t, (K * s) ^ k / (k.factorial : ℝ)) +
            M * ∫ s in (0 : ℝ)..t, (K * s) ^ N / (N.factorial : ℝ) := by
        rw [intervalIntegral.integral_add hsum_int hlast_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun k _ => hpow_int k]
      have hrhs_eval : K * (C₀ * (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..t,
            (K * s) ^ k / (k.factorial : ℝ)) +
            M * ∫ s in (0 : ℝ)..t, (K * s) ^ N / (N.factorial : ℝ)) =
          C₀ * (∑ k ∈ Finset.range N, (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            M * ((K * t) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        have e1 : ∀ A B : ℝ, K * (C₀ * A + M * B) = C₀ * (K * A) + M * (K * B) :=
          fun A B => by ring
        rw [e1, Finset.mul_sum, mul_integral_pow_div_factorial]
        simp_rw [mul_integral_pow_div_factorial]
      have hsplit : ∑ k ∈ Finset.range (N + 1), (K * t) ^ k / (k.factorial : ℝ) =
          1 + ∑ k ∈ Finset.range N, (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have hrec : φ t ≤ C₀ + K * ∫ s in (0 : ℝ)..t, φ s := by
        rw [intervalIntegral.integral_of_le ht.1]; exact hφ_rec t ht
      calc φ t ≤ C₀ + K * ∫ s in (0 : ℝ)..t, φ s := hrec
        _ ≤ C₀ + K * ∫ s in (0 : ℝ)..t, (C₀ * (∑ k ∈ Finset.range N,
              (K * s) ^ k / (k.factorial : ℝ)) + M * ((K * s) ^ N / (N.factorial : ℝ))) := by
          gcongr
        _ = C₀ * (∑ k ∈ Finset.range (N + 1), (K * t) ^ k / (k.factorial : ℝ)) +
            M * ((K * t) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
          rw [hint, hrhs_eval, hsplit]; ring
  intro t ht
  have hKt : 0 ≤ K * t := mul_nonneg hK ht.1
  have hle_exp (N : ℕ) :
      φ t ≤ C₀ * Real.exp (K * t) + M * ((K * t) ^ N / (N.factorial : ℝ)) := by
    have hsum_le := Real.sum_le_exp_of_nonneg hKt N
    calc φ t ≤ C₀ * (∑ k ∈ Finset.range N, (K * t) ^ k / (k.factorial : ℝ)) +
          M * ((K * t) ^ N / (N.factorial : ℝ)) := hiter N t ht
      _ ≤ C₀ * Real.exp (K * t) + M * ((K * t) ^ N / (N.factorial : ℝ)) := by gcongr
  have htend : Tendsto (fun N : ℕ =>
      C₀ * Real.exp (K * t) + M * ((K * t) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 (C₀ * Real.exp (K * t) + M * 0)) :=
    tendsto_const_nhds.add
      ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul M)
  simpa only [mul_zero, add_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_exp

/-- **Backward Grönwall inequality for bounded integrable functions.** If `φ` is integrable on
`(0, T]` and bounded above by `M` on `[0, T]`, and `φ t ≤ C₀ + K ∫_{(t,T]} φ` for all
`t ∈ [0, T]`, with `C₀, K ≥ 0`, then `φ t ≤ C₀ e^{K (T - t)}` for all `t ∈ [0, T]`. No
continuity of `φ` is assumed. -/
theorem gronwall_bounded_backward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hφ_int : IntegrableOn φ (Ioc 0 T)) (hφ_le_M : ∀ t ∈ Icc 0 T, φ t ≤ M)
    (hφ_rec : ∀ t ∈ Icc 0 T, φ t ≤ C₀ + K * ∫ s in Ioc t T, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ C₀ * Real.exp (K * (T - t)) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hii : IntervalIntegrable φ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hφ_int
  have hψ_ii : IntervalIntegrable (fun u : ℝ => φ (T - u)) volume 0 T := by
    simpa using (hii.comp_sub_left T).symm
  have hψ_int : IntegrableOn (fun u : ℝ => φ (T - u)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hψ_ii
  have hmem (u : ℝ) (hu : u ∈ Icc 0 T) : T - u ∈ Icc 0 T :=
    ⟨by linarith [hu.2], by linarith [hu.1, hu.2]⟩
  have hψ_rec : ∀ u ∈ Icc 0 T,
      φ (T - u) ≤ C₀ + K * ∫ s in Ioc 0 u, φ (T - s) := by
    intro u hu
    have hint : ∫ s in Ioc 0 u, φ (T - s) = ∫ s in Ioc (T - u) T, φ s := by
      rw [← intervalIntegral.integral_of_le hu.1,
        intervalIntegral.integral_comp_sub_left (fun x => φ x) T, sub_zero,
        intervalIntegral.integral_of_le (by linarith [hu.1])]
    rw [hint]
    exact hφ_rec (T - u) (hmem u hu)
  have hfwd := gronwall_bounded_forward hC₀ hK hψ_int
    (fun u hu => hφ_le_M (T - u) (hmem u hu)) hψ_rec
  have h := hfwd (T - t) (hmem t ht)
  simpa using h

end AnalysisBase.TimeSpaces
