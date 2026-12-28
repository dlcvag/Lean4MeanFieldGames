/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-! # The bound of the Picard iterates, on the time axis

In the existence proof of Øksendal's Theorem 5.2.1, the second moments
`v_k(t) = E|Y^(k+1)_t - Y^(k)_t|²` of the increments of the Picard iterates satisfy
`v_0(t) ≤ A t` and `v_{k+1}(t) ≤ A ∫_0^t v_k(s) ds` for `t ≤ T`, whence (5.2.13),
`v_k(t) ≤ A^(k+1) t^(k+1) / (k+1)!`. This file proves that bound for functions with values in
`[0, ∞]`, with the integrals taken against `timeVolume 0 t` (Lebesgue measure on `[0, t]`, on the
time axis `ℝ≥0`), and its geometric consequence `v_k(t) ≤ e^(4AT) 4⁻ᵏ`, the form in which the limit
of the iterates is taken (`exists_limit_of_lintegral_sq_sub_le`). The project's
`AnalysisBase.TimeSpaces.le_pow_mul_pow_div_factorial` is the same bound for real functions and
interval integrals.

## Main results

* `AnalysisBase.Stochastic.lintegral_ofReal_pow_timeVolume`: `∫_0^t s^k ds = t^(k+1) / (k+1)`.
* `AnalysisBase.Stochastic.le_ofReal_pow_mul_pow_div_factorial`: the bound (5.2.13).
* `AnalysisBase.Stochastic.le_ofReal_exp_mul_geometric`: `v_k(t) ≤ e^(4AT) 4⁻ᵏ`. -/

open MeasureTheory Filter

open scoped NNReal ENNReal Nat

namespace AnalysisBase.Stochastic

/-- `∫_0^t s^k ds = t^(k+1) / (k+1)`, as a lower integral against `timeVolume 0 t`. -/
theorem lintegral_ofReal_pow_timeVolume (t : ℝ≥0) (k : ℕ) :
    ∫⁻ s, ENNReal.ofReal ((s : ℝ) ^ k) ∂(timeVolume 0 t) =
      ENNReal.ofReal ((t : ℝ) ^ (k + 1) / (k + 1)) := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hind : (fun s : ℝ≥0 ↦ (Set.Icc (0 : ℝ≥0) t).indicator
      (fun s : ℝ≥0 ↦ ENNReal.ofReal ((s : ℝ) ^ k)) s) =
      fun s : ℝ≥0 ↦ (Set.Icc (0 : ℝ) t).indicator (fun x : ℝ ↦ ENNReal.ofReal (x ^ k)) s := by
    funext s
    by_cases hs : s ≤ t
    · rw [Set.indicator_of_mem (by exact ⟨zero_le, hs⟩),
        Set.indicator_of_mem (by exact ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩)]
    · rw [Set.indicator_of_notMem (fun (h : s ∈ Set.Icc (0 : ℝ≥0) t) ↦ hs h.2),
        Set.indicator_of_notMem
          (fun (h : (s : ℝ) ∈ Set.Icc (0 : ℝ) t) ↦ hs (NNReal.coe_le_coe.1 h.2))]
  have h1 : ∫⁻ s, ENNReal.ofReal ((s : ℝ) ^ k) ∂(timeVolume 0 t) =
      ∫⁻ x in Set.Icc (0 : ℝ) t, ENNReal.ofReal (x ^ k) := by
    rw [timeVolume, ← lintegral_indicator measurableSet_Icc, hind,
      ← he.lintegral_map (fun x ↦ (Set.Icc (0 : ℝ) t).indicator
        (fun x : ℝ ↦ ENNReal.ofReal (x ^ k)) x), he.map_comap, NNReal.range_coe,
      lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 Set.Icc_subset_Ici_self]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal
    ((continuous_pow k).integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ pow_nonneg hx.1 k),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg, integral_pow]
  simp

/-- **The bound of the Picard iterates** (Øksendal (5.2.13)): if `v_0(t) ≤ A t` and
`v_{k+1}(t) ≤ A ∫_0^t v_k(s) ds` for `t ≤ T`, with `A ≥ 0`, then
`v_k(t) ≤ A^(k+1) t^(k+1) / (k+1)!` for `t ≤ T`. -/
theorem le_ofReal_pow_mul_pow_div_factorial {T : ℝ≥0} {A : ℝ} (hA : 0 ≤ A)
    {v : ℕ → ℝ≥0 → ℝ≥0∞} (h0 : ∀ t ≤ T, v 0 t ≤ ENNReal.ofReal (A * t))
    (hstep : ∀ k, ∀ t ≤ T, v (k + 1) t ≤ ENNReal.ofReal A * ∫⁻ s, v k s ∂(timeVolume 0 t)) :
    ∀ k, ∀ t ≤ T,
      v k t ≤ ENNReal.ofReal (A ^ (k + 1) * (t : ℝ) ^ (k + 1) / (k + 1)!) := by
  intro k
  induction k with
  | zero => intro t ht; simpa using h0 t ht
  | succ k ih =>
    intro t ht
    have hae : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t := by
      rw [timeVolume]
      exact ae_restrict_mem measurableSet_Icc
    have hc : 0 ≤ A ^ (k + 1) / ((k + 1)! : ℝ) := by positivity
    calc v (k + 1) t ≤ ENNReal.ofReal A * ∫⁻ s, v k s ∂(timeVolume 0 t) := hstep k t ht
      _ ≤ ENNReal.ofReal A * ∫⁻ s, ENNReal.ofReal (A ^ (k + 1) / (k + 1)!) *
          ENNReal.ofReal ((s : ℝ) ^ (k + 1)) ∂(timeVolume 0 t) := by
        gcongr ENNReal.ofReal A * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with s hs
        refine (ih s (hs.2.trans ht)).trans_eq ?_
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring
      _ = ENNReal.ofReal (A ^ (k + 1 + 1) * (t : ℝ) ^ (k + 1 + 1) / (k + 1 + 1)!) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_ofReal_pow_timeVolume,
          ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hA]
        congr 1
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        field_simp
        ring

/-- **The geometric form of the bound of the Picard iterates**: if `v_0(t) ≤ A t` and
`v_{k+1}(t) ≤ A ∫_0^t v_k(s) ds` for `t ≤ T`, with `A ≥ 0`, then `v_k(t) ≤ e^(4AT) 4⁻ᵏ` for
`t ≤ T`. -/
theorem le_ofReal_exp_mul_geometric {T : ℝ≥0} {A : ℝ} (hA : 0 ≤ A)
    {v : ℕ → ℝ≥0 → ℝ≥0∞} (h0 : ∀ t ≤ T, v 0 t ≤ ENNReal.ofReal (A * t))
    (hstep : ∀ k, ∀ t ≤ T, v (k + 1) t ≤ ENNReal.ofReal A * ∫⁻ s, v k s ∂(timeVolume 0 t)) :
    ∀ k, ∀ t ≤ T, v k t ≤ ENNReal.ofReal (Real.exp (4 * A * T) * (1 / 4) ^ k) := by
  intro k t ht
  refine (le_ofReal_pow_mul_pow_div_factorial hA h0 hstep k t ht).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  have hf : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  have h1 : A ^ (k + 1) * (t : ℝ) ^ (k + 1) / (k + 1)! ≤
      (4 * A * T) ^ (k + 1) / (k + 1)! * (1 / 4) ^ (k + 1) := by
    have e1 : A ^ (k + 1) * (t : ℝ) ^ (k + 1) = (A * t) ^ (k + 1) := (mul_pow _ _ _).symm
    have e2 : (4 * A * T) ^ (k + 1) / (k + 1)! * (1 / 4 : ℝ) ^ (k + 1) =
        (A * T) ^ (k + 1) / (k + 1)! := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 2
      ring
    rw [e1, e2]
    gcongr
  have h2 := Real.pow_div_factorial_le_exp (4 * A * T) (by positivity) (k + 1)
  calc A ^ (k + 1) * (t : ℝ) ^ (k + 1) / (k + 1)!
      ≤ (4 * A * T) ^ (k + 1) / (k + 1)! * (1 / 4) ^ (k + 1) := h1
    _ ≤ Real.exp (4 * A * T) * (1 / 4) ^ (k + 1) := by gcongr
    _ ≤ Real.exp (4 * A * T) * (1 / 4) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_succ k)) (Real.exp_pos _).le

end AnalysisBase.Stochastic
