/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Kolmogorov's continuity argument on the dyadic times: the probabilistic half

Øksendal, *Stochastic Differential Equations*, Theorem 2.2.3 (Kolmogorov's continuity theorem),
applied to Brownian motion through its fourth moment (2.2.14), which in dimension one reads
`E[|B_t - B_s|⁴] = 3 |t - s|²`.

Let `Y` be a real process known at the dyadic times `k / 2 ^ n`, such that each increment
`Y_{(k + 1) / 2 ^ n} - Y_{k / 2 ^ n}` between consecutive dyadic points of level `n` is a centred
Gaussian with variance `2 ^ (-n)`. Markov's inequality with the fourth moment bounds the
probability that one such increment exceeds `(9 / 10) ^ n` by `c 4 ^ (-n) (10 / 9) ^ (4 n)`, where
`c = E[Z⁴]` for a standard Gaussian `Z` (its value, `3`, isn't needed). On `[0, N]` there are
`N 2 ^ n` increments of level `n`, so the probability that one of them exceeds `(9 / 10) ^ n` is
at most `c N (5000 / 6561) ^ n`, which is summable in `n`. The Borel–Cantelli lemma then shows
that, almost surely, for every `N` the increments of level `n` on `[0, N]` are at most
`(9 / 10) ^ n` for all large `n`. Only the laws of the increments are used, not their
independence.

## Main results

* `AnalysisBase.Stochastic.ae_abs_dyadic_increment_le`: almost surely, for every `N` there is an
  `m` such that `|Y_{(k + 1) / 2 ^ n} - Y_{k / 2 ^ n}| ≤ (9 / 10) ^ n` for all `n ≥ m` and all
  `k < N 2 ^ n`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The scaling of the fourth moment of a centred Gaussian: `E[X⁴] = v² E[Z⁴]` for
`X ∼ N(0, v)` and `Z ∼ N(0, 1)`. -/
private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 * ∫ z, z ^ 4 ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun z ↦ Real.sqrt v * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integral_map (measurable_const_mul _).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable,
    ← integral_const_mul]
  congr 1
  funext z
  rw [mul_pow, show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring,
    Real.sq_sqrt (NNReal.coe_nonneg v)]

/-- The fourth power is integrable for a centred Gaussian distribution. -/
private lemma integrable_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
  have h4 : MemLp (id : ℝ → ℝ) ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) 4
  refine h4.integrable_norm_pow'.congr (Eventually.of_forall fun x ↦ ?_)
  change ‖x‖ ^ 4 = x ^ 4
  rw [Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩]

/-- **Markov's inequality with the fourth moment** for a centred Gaussian random variable: if
`X ∼ N(0, v)` and `0 < ε`, then `P(ε < |X|) ≤ v² E[Z⁴] / ε⁴`, with `Z ∼ N(0, 1)`. -/
private lemma measure_lt_abs_le_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε < |X ω|} ≤
      ENNReal.ofReal ((v : ℝ) ^ 2 * (∫ z, z ^ 4 ∂(gaussianReal 0 1)) / ε ^ 4) := by
  have hint : Integrable (fun ω ↦ X ω ^ 4) P :=
    hX.integrable_fun_comp (integrable_pow_four_gaussianReal v)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ by positivity) hint (ε ^ 4)
  have hlaw : ∫ ω, X ω ^ 4 ∂P = (v : ℝ) ^ 2 * ∫ z, z ^ 4 ∂(gaussianReal 0 1) := by
    rw [← integral_pow_four_gaussianReal]
    exact hX.integral_comp (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable
  have hsub : {ω | ε < |X ω|} ⊆ {ω | ε ^ 4 ≤ X ω ^ 4} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc ε ^ 4 ≤ |X ω| ^ 4 := pow_le_pow_left₀ hε.le hω.le 4
      _ = X ω ^ 4 := Even.pow_abs ⟨2, rfl⟩ _
  calc P {ω | ε < |X ω|} ≤ P {ω | ε ^ 4 ≤ X ω ^ 4} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | ε ^ 4 ≤ X ω ^ 4}) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((v : ℝ) ^ 2 * (∫ z, z ^ 4 ∂(gaussianReal 0 1)) / ε ^ 4) := by
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (by positivity), mul_comm]
      linarith

/-- The arithmetic of the union bound:
`2 ^ n ((2 ^ n)⁻¹)² / ((9 / 10) ^ n)⁴ = (5000 / 6561) ^ n`. -/
private lemma two_pow_mul_inv_sq_div (n : ℕ) :
    (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹) ^ 2 / ((9 / 10 : ℝ) ^ n) ^ 4 = (5000 / 6561 : ℝ) ^ n := by
  rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm n 4, pow_mul, pow_mul,
    ← mul_pow, ← div_pow]
  norm_num

/-- **Kolmogorov's continuity argument on the dyadic times, probabilistic half** (Øksendal,
Theorem 2.2.3 with the fourth moment (2.2.14)). Let `Y` be a real process whose increment
`Y_{(k + 1) / 2 ^ n} - Y_{k / 2 ^ n}` between consecutive dyadic times of level `n` is, for every
`n` and `k`, a centred Gaussian with variance `2 ^ (-n)`. Then almost surely, for every `N`, the
increments of level `n` on `[0, N]` are at most `(9 / 10) ^ n` for all large `n`: there is an `m`
such that `|Y_{(k + 1) / 2 ^ n} - Y_{k / 2 ^ n}| ≤ (9 / 10) ^ n` for all `n ≥ m` and
`k < N 2 ^ n`. -/
theorem ae_abs_dyadic_increment_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hY : ∀ n k : ℕ, HasLaw
      (fun ω ↦ Y (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - Y ((k : ℝ≥0) / 2 ^ n) ω)
      (gaussianReal 0 (2 ^ n)⁻¹) P) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ m : ℕ, ∀ n ≥ m, ∀ k < N * 2 ^ n,
      |Y (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - Y ((k : ℝ≥0) / 2 ^ n) ω| ≤ (9 / 10 : ℝ) ^ n := by
  set c : ℝ := ∫ z, z ^ 4 ∂(gaussianReal 0 1)
  have hc : 0 ≤ c := integral_nonneg fun z ↦ by positivity
  -- The event that an increment of level `n` on `[0, N]` exceeds `(9 / 10) ^ n`.
  set bad : ℕ → ℕ → Set Ω := fun N n ↦ ⋃ k ∈ Finset.range (N * 2 ^ n),
    {ω | (9 / 10 : ℝ) ^ n < |Y (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - Y ((k : ℝ≥0) / 2 ^ n) ω|}
    with hbad_def
  have hbad : ∀ N n : ℕ, P (bad N n) ≤ ENNReal.ofReal (N * c * (5000 / 6561 : ℝ) ^ n) := by
    intro N n
    calc P (bad N n)
        ≤ ∑ k ∈ Finset.range (N * 2 ^ n), P {ω | (9 / 10 : ℝ) ^ n <
            |Y (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - Y ((k : ℝ≥0) / 2 ^ n) ω|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (N * 2 ^ n), ENNReal.ofReal
            ((((2 ^ n)⁻¹ : ℝ≥0) : ℝ) ^ 2 * c / ((9 / 10 : ℝ) ^ n) ^ 4) := by
          gcongr with k hk
          exact measure_lt_abs_le_of_hasLaw_gaussianReal (hY n k) (by positivity)
      _ = ENNReal.ofReal (((N * 2 ^ n : ℕ) : ℝ) *
            ((((2 ^ n)⁻¹ : ℝ≥0) : ℝ) ^ 2 * c / ((9 / 10 : ℝ) ^ n) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (N * c * (5000 / 6561 : ℝ) ^ n) := by
          rw [← two_pow_mul_inv_sq_div n]
          congr 1
          push_cast
          ring
  have hsum : ∀ N : ℕ, ∑' n, P (bad N n) ≠ ∞ := by
    intro N
    have hs : Summable fun n : ℕ ↦ (N : ℝ) * c * (5000 / 6561 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hbad N))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 fun N ↦ ae_eventually_notMem (hsum N)] with ω hω N
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hω N)
  refine ⟨m, fun n hn k hk ↦ ?_⟩
  have h := hm n hn
  simp only [hbad_def, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, not_exists,
    not_lt] at h
  exact h k hk

end AnalysisBase.Stochastic
