/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.DyadicExtension

/-!
# Kolmogorov's continuity theorem on the dyadic times: the probabilistic half

Øksendal, *Stochastic Differential Equations*, Theorem 2.2.3 (Kolmogorov's continuity theorem).
Let `X` be a real process such that for every `T > 0` there are positive constants `α`, `β`, `D`
with `E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for `0 ≤ s, t ≤ T` (2.2.13), the expectation being
the lower Lebesgue integral.

Fix `N` and take the constants for `T = N + 1`. Markov's inequality bounds the probability that
one increment `X_{(k + 1) / 2 ^ n} - X_{k / 2 ^ n}` between consecutive dyadic points of level `n`
in `[0, N]` is at least `a n = (n + 1) ^ (-2)` by `D 2 ^ (-n (1 + β)) (n + 1) ^ (2 α)`. There are
`N 2 ^ n` such increments, so the probability that one of them is at least `a n` is at most
`N D (n + 1) ^ (2 α) 2 ^ (-n β)`, which is summable in `n`. The Borel–Cantelli lemma then shows
that, almost surely, for every `N` the increments of level `n` on `[0, N]` are at most `a n` for
all large `n`. The threshold `a` is summable and the same for every `N`, so almost every path has
bounded dyadic increments in the sense of `DyadicIncrementsBounded`, and `DyadicExtension.lean`
extends it continuously from the dyadic points.

## Main results

* `AnalysisBase.Stochastic.summable_inv_add_one_sq`: the threshold `a n = (n + 1) ^ (-2)` is
  summable.
* `AnalysisBase.Stochastic.meas_le_abs_le_of_lintegral_rpow_le`: Markov's inequality with a
  moment of order `α > 0`.
* `AnalysisBase.Stochastic.ae_dyadicIncrementsBounded_of_lintegral_le`: under Kolmogorov's
  condition, almost every path has dyadic increments bounded by `a`.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The threshold `(n + 1) ^ (-2)` for the dyadic increments of level `n` is summable. -/
theorem summable_inv_add_one_sq : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
    (Real.summable_nat_pow_inv.mpr one_lt_two)
  push_cast at h
  exact h

/-- `(n + 1) ^ K r ^ n` is summable in `n` for a natural `K` and `0 < r < 1`. -/
private lemma summable_add_one_pow_mul_geometric (K : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ K * r ^ n := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr0]
  have h := ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ K * r ^ n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one K hr)).mul_left r⁻¹
  refine h.congr fun n ↦ ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- `((n + 1) ^ 2) ^ p r ^ n` is summable in `n` for a real `p` and `0 < r < 1`. -/
private lemma summable_add_one_sq_rpow_mul_geometric (p : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2) ^ p * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_add_one_pow_mul_geometric (2 * ⌈p⌉₊) hr0 hr1)
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  gcongr
  calc (((n : ℝ) + 1) ^ 2) ^ p ≤ (((n : ℝ) + 1) ^ 2) ^ (⌈p⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
    _ = ((n : ℝ) + 1) ^ (2 * ⌈p⌉₊) := by rw [Real.rpow_natCast, ← pow_mul]

/-- **Markov's inequality with a moment of order `α > 0`**: if `E[|Z|^α] ≤ M`, then
`P(ε ≤ |Z|) ≤ M / ε ^ α` for every `ε > 0`. -/
theorem meas_le_abs_le_of_lintegral_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {α ε M : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (h : ∫⁻ ω, ‖Z ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal M) :
    P {ω | ε ≤ |Z ω|} ≤ ENNReal.ofReal (M / ε ^ α) := by
  have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  have hsub : {ω | ε ≤ |Z ω|} ⊆ {ω | ENNReal.ofReal (ε ^ α) ≤ ‖Z ω‖ₑ ^ α} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le hω hα.le)
  calc P {ω | ε ≤ |Z ω|} ≤ P {ω | ENNReal.ofReal (ε ^ α) ≤ ‖Z ω‖ₑ ^ α} := measure_mono hsub
    _ ≤ (∫⁻ ω, ‖Z ω‖ₑ ^ α ∂P) / ENNReal.ofReal (ε ^ α) :=
        meas_ge_le_lintegral_div (hZ.enorm.pow_const α) (ENNReal.ofReal_pos.mpr hεα).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal M / ENNReal.ofReal (ε ^ α) := by gcongr
    _ = ENNReal.ofReal (M / ε ^ α) := (ENNReal.ofReal_div_of_pos hεα).symm

/-- The arithmetic of Markov's inequality for one dyadic increment of level `n`:
`D ((2 ^ n)⁻¹) ^ (1 + β) / ((n + 1) ^ (-2)) ^ α = (2 ^ n)⁻¹ D ((n + 1) ^ 2) ^ α (2 ^ (-β)) ^ n`. -/
private lemma mul_inv_two_pow_rpow_div (n : ℕ) (α β D : ℝ) :
    D * (((2 : ℝ) ^ n)⁻¹) ^ (1 + β) / ((((n : ℝ) + 1) ^ 2)⁻¹) ^ α =
      ((2 : ℝ) ^ n)⁻¹ * (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n)) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hq : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hpow : ((2 : ℝ) ^ n) ^ β = ((2 : ℝ) ^ β) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (n : ℝ) β, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [Real.rpow_add (inv_pos.mpr h2), Real.rpow_one, Real.inv_rpow h2.le, Real.inv_rpow hq.le,
    hpow, inv_pow]
  have hqα : 0 < (((n : ℝ) + 1) ^ 2) ^ α := Real.rpow_pos_of_pos hq α
  field_simp

/-- **Kolmogorov's continuity theorem on the dyadic times, probabilistic half** (Øksendal,
Theorem 2.2.3). Let `X` be a real process with measurable values such that for every `T > 0`
there are positive constants `α`, `β`, `D` with `E[|X_t - X_s|^α] ≤ D |t - s|^(1 + β)` for
`0 ≤ s, t ≤ T`. Then almost every path has bounded dyadic increments for the summable threshold
`a n = (n + 1) ^ (-2)`: for every `N` there is an `m` such that
`|X_{(k + 1) / 2 ^ n} - X_{k / 2 ^ n}| ≤ (n + 1) ^ (-2)` for all `n ≥ m` and `k < N 2 ^ n`. -/
theorem ae_dyadicIncrementsBounded_of_lintegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : ∀ T : ℝ≥0, 0 < T → ∃ α β D : ℝ, 0 < α ∧ 0 < β ∧ 0 < D ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
        ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ α ∂P ≤ ENNReal.ofReal (D * |(t : ℝ) - s| ^ (1 + β))) :
    ∀ᵐ ω ∂P, DyadicIncrementsBounded (fun n ↦ (((n : ℝ) + 1) ^ 2)⁻¹) (X · ω) := by
  have key : ∀ N : ℕ, ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ n ≥ m, ∀ k < N * 2 ^ n,
      |X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω| ≤
        (((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro N
    obtain ⟨α, β, D, hα, hβ, hD, hmom⟩ := hX ((N : ℝ≥0) + 1) (by positivity)
    have hr1 : ((2 : ℝ) ^ β)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hβ)
    -- One increment of level `n` in `[0, N]` is at least `(n + 1) ^ (-2)` with small probability.
    have hone : ∀ n k : ℕ, k < N * 2 ^ n →
        P {ω | (((n : ℝ) + 1) ^ 2)⁻¹ ≤
          |X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω|} ≤
          ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ *
            (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n))) := by
      intro n k hk
      have hk1 : ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n ≤ (N : ℝ≥0) + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : ((k + 1 : ℕ) : ℝ≥0) ≤ ((N * 2 ^ n : ℕ) : ℝ≥0) := Nat.cast_le.mpr hk
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right le_self_add (by positivity))
      have hk0 : (k : ℝ≥0) / 2 ^ n ≤ (N : ℝ≥0) + 1 := by
        refine le_trans ?_ hk1
        gcongr
        exact_mod_cast Nat.le_succ k
      have hdist : |((((k + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) - (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)| =
          ((2 : ℝ) ^ n)⁻¹ := by
        push_cast
        rw [← sub_div, add_sub_cancel_left, one_div, abs_of_nonneg (by positivity)]
      have hm := hmom _ _ hk0 hk1
      rw [hdist] at hm
      refine (meas_le_abs_le_of_lintegral_rpow_le
        (Z := fun ω ↦ X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω)
        ((hXm _).sub (hXm _)).aemeasurable hα (by positivity) hm).trans_eq ?_
      rw [mul_inv_two_pow_rpow_div]
    -- The event that an increment of level `n` in `[0, N]` is at least `(n + 1) ^ (-2)`.
    set bad : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Finset.range (N * 2 ^ n),
      {ω | (((n : ℝ) + 1) ^ 2)⁻¹ ≤
        |X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω|} with hbad_def
    have hbad : ∀ n : ℕ, P (bad n) ≤
        ENNReal.ofReal (N * (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n))) := by
      intro n
      calc P (bad n)
          ≤ ∑ k ∈ Finset.range (N * 2 ^ n), P {ω | (((n : ℝ) + 1) ^ 2)⁻¹ ≤
              |X (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - X ((k : ℝ≥0) / 2 ^ n) ω|} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range (N * 2 ^ n), ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹ *
              (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n))) :=
            Finset.sum_le_sum fun k hk ↦ hone n k (Finset.mem_range.mp hk)
        _ = ENNReal.ofReal (((N * 2 ^ n : ℕ) : ℝ) * (((2 : ℝ) ^ n)⁻¹ *
              (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (N * (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n))) := by
            congr 1
            push_cast
            rw [mul_assoc, ← mul_assoc ((2 : ℝ) ^ n), mul_inv_cancel₀ (by positivity), one_mul]
    have hs : Summable fun n : ℕ ↦
        (N : ℝ) * (D * ((((n : ℝ) + 1) ^ 2) ^ α * (((2 : ℝ) ^ β)⁻¹) ^ n)) :=
      ((summable_add_one_sq_rpow_mul_geometric α (by positivity) hr1).mul_left D).mul_left (N : ℝ)
    have hsum : ∑' n, P (bad n) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨m, hm⟩ := eventually_atTop.1 hω
    refine ⟨m, fun n hn k hk ↦ ?_⟩
    have h := hm n hn
    simp only [hbad_def, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_exists,
      not_le] at h
    exact (h k hk).le
  filter_upwards [ae_all_iff.2 key] with ω hω
  exact hω

end AnalysisBase.Stochastic
