/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# The bound of the Picard iterates

This file is groundwork for the existence part of Øksendal's Theorem 5.2.1, where the Picard
iterates satisfy `E|Y^(k+1)_t - Y^(k)_t|² ≤ A^(k+1) t^(k+1) / (k+1)!`, by induction from a
recursive integral inequality. The deterministic core is proved here.

## Main results

* `AnalysisBase.TimeSpaces.le_pow_mul_pow_div_factorial`: if `v 0 t ≤ A t` and
  `v (k + 1) t ≤ A ∫_0^t v k` on `[0, T]`, then `v k t ≤ A^(k+1) t^(k+1) / (k+1)!` there.
-/

namespace AnalysisBase.TimeSpaces

open MeasureTheory

/-- **The bound of the Picard iterates** (Øksendal, proof of Theorem 5.2.1): if
`v 0 t ≤ A t` and `v (k + 1) t ≤ A ∫_0^t v k` on `[0, T]`, with `0 ≤ A` and each `v k`
integrable on `[0, T]`, then `v k t ≤ A^(k+1) t^(k+1) / (k+1)!` on `[0, T]`. -/
theorem le_pow_mul_pow_div_factorial {v : ℕ → ℝ → ℝ} {A T : ℝ} (hA : 0 ≤ A)
    (hv : ∀ k, IntervalIntegrable (v k) MeasureTheory.volume 0 T)
    (h0 : ∀ t ∈ Set.Icc 0 T, v 0 t ≤ A * t)
    (hstep : ∀ k, ∀ t ∈ Set.Icc 0 T, v (k + 1) t ≤ A * ∫ s in (0 : ℝ)..t, v k s) :
    ∀ k, ∀ t ∈ Set.Icc 0 T,
      v k t ≤ A ^ (k + 1) * t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  intro k
  induction k with
  | zero => intro t ht; simpa using h0 t ht
  | succ k ih =>
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht0, Set.uIcc_of_le (ht0.trans ht.2)]
      exact Set.Icc_subset_Icc le_rfl ht.2
    have hint : IntervalIntegrable (v k) volume 0 t :=
      (hv k).mono_set hsub
    have hcont : Continuous fun s : ℝ => A ^ (k + 1) * s ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      fun_prop
    have hmono : ∫ s in (0 : ℝ)..t, v k s ≤
        ∫ s in (0 : ℝ)..t, A ^ (k + 1) * s ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      refine intervalIntegral.integral_mono_on ht0 hint (hcont.intervalIntegrable _ _) ?_
      intro s hs
      exact ih s ⟨hs.1, hs.2.trans ht.2⟩
    have hcalc : ∫ s in (0 : ℝ)..t, A ^ (k + 1) * s ^ (k + 1) / ((k + 1).factorial : ℝ) =
        A ^ (k + 1) * t ^ (k + 2) / ((k + 2) * ((k + 1).factorial : ℝ)) := by
      have : (fun s : ℝ => A ^ (k + 1) * s ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          fun s => (A ^ (k + 1) / ((k + 1).factorial : ℝ)) * s ^ (k + 1) := by
        funext s; ring
      rw [this, intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      field_simp
      ring
    calc v (k + 1) t ≤ A * ∫ s in (0 : ℝ)..t, v k s := hstep k t ht
      _ ≤ A * (A ^ (k + 1) * t ^ (k + 2) / ((k + 2) * ((k + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (hmono.trans hcalc.le) hA
      _ = A ^ (k + 1 + 1) * t ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        field_simp
        ring

end AnalysisBase.TimeSpaces
