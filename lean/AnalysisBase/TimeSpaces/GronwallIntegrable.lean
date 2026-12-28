/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.CauchyLipschitz

/-!
# Grönwall's inequality for an integrable function

`gronwall_integral_le` needs the function to be continuous. This file removes that hypothesis:
an interval-integrable `v` with `v t ≤ F + A * ∫ s in 0..t, v s` satisfies
`v t ≤ F * exp (A * t)`. It is groundwork for the uniqueness in Øksendal's *Stochastic
Differential Equations*, Theorem 5.2.1, inequality (5.2.9), where `v(t) = E|X_t − X̂_t|²` is
integrable but not known to be continuous.

## Main results

* `AnalysisBase.TimeSpaces.le_mul_exp_of_le_add_integral`: Grönwall's inequality for an
  interval-integrable function.
-/

namespace AnalysisBase.TimeSpaces

open Set MeasureTheory

/-- **Grönwall's inequality for an integrable function**: if `v` is integrable on `[0, T]` and
`v t ≤ F + A * ∫ s in 0..t, v s` for every `t ∈ [0, T]`, with `0 ≤ A`, then
`v t ≤ F * exp (A * t)` for every `t ∈ [0, T]`. Unlike `gronwall_integral_le`, `v` need not be
continuous. -/
theorem le_mul_exp_of_le_add_integral {v : ℝ → ℝ} {F A T : ℝ} (hA : 0 ≤ A)
    (hv : IntervalIntegrable v MeasureTheory.volume 0 T)
    (h : ∀ t ∈ Set.Icc 0 T, v t ≤ F + A * ∫ s in (0 : ℝ)..t, v s) :
    ∀ t ∈ Set.Icc 0 T, v t ≤ F * Real.exp (A * t) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have huIcc : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  set u : ℝ → ℝ := fun t => F + A * ∫ s in (0 : ℝ)..t, v s with hu
  have hcont : ContinuousOn u (Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, v s) (Set.Icc 0 T) := by
      have := intervalIntegral.continuousOn_primitive_interval' hv
        (a := 0) (by rw [huIcc]; exact ⟨le_rfl, hT⟩)
      rwa [huIcc] at this
    exact continuousOn_const.add (continuousOn_const.mul h1)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ F + A * ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hvt : IntervalIntegrable v MeasureTheory.volume 0 t :=
      hv.mono_set (by rw [huIcc, Set.uIcc_of_le ht0]; exact hsub)
    have hut : IntervalIntegrable u MeasureTheory.volume 0 t :=
      (hcont.mono hsub).intervalIntegrable_of_Icc ht0
    have hmono : ∫ s in (0 : ℝ)..t, v s ≤ ∫ s in (0 : ℝ)..t, u s :=
      intervalIntegral.integral_mono_on ht0 hvt hut (fun s hs => h s (hsub hs))
    have : A * ∫ s in (0 : ℝ)..t, v s ≤ A * ∫ s in (0 : ℝ)..t, u s :=
      mul_le_mul_of_nonneg_left hmono hA
    simp only [hu] at this ⊢
    linarith
  have key := gronwall_integral_le hA hcont hbound t ht
  have hvu : v t ≤ u t := h t ht
  simpa using hvu.trans key

end AnalysisBase.TimeSpaces
