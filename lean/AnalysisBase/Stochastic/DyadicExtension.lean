/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Extending a function continuously from the dyadic points

This file is the deterministic half of Kolmogorov's continuity argument (Øksendal, *Stochastic
Differential Equations*, Theorem 2.2.3), on the dyadic times `k / 2 ^ n`. It uses no probability.

The level-`n` dyadic floor `dyadicFloor n t = ⌊t 2 ^ n⌋ / 2 ^ n` of a time `t ≥ 0` is the largest
dyadic point of level `n` at or below `t`. A function `x : ℝ≥0 → ℝ` has bounded dyadic increments,
`DyadicIncrementsBounded a x`, if on every interval `[0, N]` its increments between consecutive
dyadic points of level `n` are at most `a n` for every level `n` beyond some `m` depending on `N`.
Its extension from the dyadic points, `dyadicExtension x t`, is the limit of `x` along the dyadic
floors of `t`.

When `a` is summable, consecutive dyadic floors of `t` are at most one step of the finer level
apart, so `n ↦ x (dyadicFloor n t)` is a Cauchy sequence whose distance from its limit is at most
the tail `∑_{l > n} a l`. Two times closer than `2 ^ (-n)` have level-`n` dyadic floors at most one
step apart, so the extension moves by at most twice that tail plus `a n` between them, and is
continuous. It agrees with `x` at the dyadic points.

## Main results

* `AnalysisBase.Stochastic.tendsto_dyadicExtension`: the values of `x` along the dyadic floors of
  `t` converge to `dyadicExtension x t`.
* `AnalysisBase.Stochastic.continuous_dyadicExtension`: the extension is continuous.
* `AnalysisBase.Stochastic.dyadicExtension_natCast_div`: the extension agrees with `x` at every
  dyadic point `k / 2 ^ n`.
-/

open Filter Topology
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The level-`n` dyadic floor of `t`: the largest dyadic point `k / 2 ^ n` that is `≤ t`. -/
noncomputable def dyadicFloor (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

/-- `x` has increments at most `a n` between consecutive dyadic points of level `n` in `[0, N]`,
for every `N` and every level `n` beyond some `m` depending on `N`. -/
def DyadicIncrementsBounded (a : ℕ → ℝ) (x : ℝ≥0 → ℝ) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, ∀ n ≥ m, ∀ k < N * 2 ^ n,
    |x (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - x ((k : ℝ≥0) / 2 ^ n)| ≤ a n

/-- The extension of `x` from the dyadic points: the limit of `x` along the dyadic floors of `t`. -/
noncomputable def dyadicExtension (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n ↦ x (dyadicFloor n t)

/-- The dyadic floor of `t` is at most `t`. -/
theorem dyadicFloor_le (n : ℕ) (t : ℝ≥0) : dyadicFloor n t ≤ t := by
  rw [dyadicFloor, div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

/-- The dyadic floor of `t` is within `2 ^ (-n)` of `t`. -/
theorem le_dyadicFloor_add (n : ℕ) (t : ℝ≥0) : t ≤ dyadicFloor n t + (2 ^ n)⁻¹ := by
  rw [dyadicFloor, ← one_div, ← add_div, le_div_iff₀ (by positivity)]
  exact (Nat.lt_floor_add_one _).le

/-- The index of the level-`n` dyadic floor is half that of the level-`(n + 1)` one. -/
private lemma floor_mul_two_pow_succ_div_two (n : ℕ) (t : ℝ≥0) :
    ⌊t * 2 ^ (n + 1)⌋₊ / 2 = ⌊t * 2 ^ n⌋₊ := by
  rw [← Nat.floor_div_ofNat, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ two_ne_zero]

/-- A dyadic point of level `n` written at level `n + 1`. -/
private lemma natCast_two_mul_div_two_pow_succ (i n : ℕ) :
    ((2 * i : ℕ) : ℝ≥0) / 2 ^ (n + 1) = (i : ℝ≥0) / 2 ^ n := by
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm (2 : ℝ≥0) (i : ℝ≥0),
    mul_div_mul_right _ _ two_ne_zero]

/-- Below `N`, the index of the level-`n` dyadic floor is below `N * 2 ^ n`. -/
private lemma floor_mul_two_pow_lt {N : ℕ} {t : ℝ≥0} (ht : t < N) (n : ℕ) :
    ⌊t * 2 ^ n⌋₊ < N * 2 ^ n := by
  rw [Nat.floor_lt zero_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_lt_mul_of_pos_right ht (by positivity)

/-- Two dyadic points of level `n ≥ m` in `[0, N)`, equal or consecutive: the increment of `x`
between them is at most `a n`. -/
private lemma abs_sub_le_of_adjacent {a : ℕ → ℝ} {x : ℝ≥0 → ℝ} {N m : ℕ}
    (hm : ∀ n ≥ m, ∀ k < N * 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - x ((k : ℝ≥0) / 2 ^ n)| ≤ a n)
    {n i j : ℕ} (hn : m ≤ n) (hij : i ≤ j) (hji : j ≤ i + 1) (hj : j < N * 2 ^ n) :
    |x ((j : ℝ≥0) / 2 ^ n) - x ((i : ℝ≥0) / 2 ^ n)| ≤ a n := by
  obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
  · rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans (hm n hn 0 (by omega))
  · exact hm n hn i (by omega)

/-- One step of the dyadic floors of `t < N`: from level `n` to level `n + 1 ≥ m`, `x` moves by
at most `a (n + 1)`. -/
private lemma dist_dyadicFloor_succ_le {a : ℕ → ℝ} {x : ℝ≥0 → ℝ} {N m : ℕ}
    (hm : ∀ n ≥ m, ∀ k < N * 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - x ((k : ℝ≥0) / 2 ^ n)| ≤ a n)
    {t : ℝ≥0} (ht : t < N) {n : ℕ} (hn : m ≤ n + 1) :
    dist (x (dyadicFloor n t)) (x (dyadicFloor (n + 1) t)) ≤ a (n + 1) := by
  have h1 : dyadicFloor n t = ((2 * (⌊t * 2 ^ (n + 1)⌋₊ / 2) : ℕ) : ℝ≥0) / 2 ^ (n + 1) := by
    rw [dyadicFloor, natCast_two_mul_div_two_pow_succ, floor_mul_two_pow_succ_div_two]
  rw [h1, Real.dist_eq, abs_sub_comm]
  exact abs_sub_le_of_adjacent hm hn (by omega) (by omega) (floor_mul_two_pow_lt ht _)

/-- The steps of the dyadic floors of `t < N` from level `n ≥ m` on, shifted to start at `0`. -/
private lemma dist_dyadicFloor_add_succ_le {a : ℕ → ℝ} {x : ℝ≥0 → ℝ} {N m : ℕ}
    (hm : ∀ n ≥ m, ∀ k < N * 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - x ((k : ℝ≥0) / 2 ^ n)| ≤ a n)
    {t : ℝ≥0} (ht : t < N) {n : ℕ} (hn : m ≤ n) (l : ℕ) :
    dist (x (dyadicFloor (l + n) t)) (x (dyadicFloor (l.succ + n) t)) ≤ a (l + (n + 1)) := by
  rw [Nat.succ_add]
  exact dist_dyadicFloor_succ_le hm ht (by omega)

/-- The values of `x` along the dyadic floors of `t` converge to `dyadicExtension x t`. -/
theorem tendsto_dyadicExtension {a : ℕ → ℝ} (ha : Summable a) {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded a x) (t : ℝ≥0) :
    Tendsto (fun n ↦ x (dyadicFloor n t)) atTop (𝓝 (dyadicExtension x t)) := by
  obtain ⟨m, hm⟩ := hx (⌊t⌋₊ + 1)
  have ht : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one t
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable (f := fun l ↦ x (dyadicFloor (l + m) t)) _
      (dist_dyadicFloor_add_succ_le hm ht le_rfl) ((summable_nat_add_iff (m + 1)).mpr ha))
  exact tendsto_nhds_limUnder
    ⟨L, (tendsto_add_atTop_iff_nat (f := fun n ↦ x (dyadicFloor n t)) m).mp hL⟩

/-- The distance from `x` at the level-`n` dyadic floor of `t < N` to the extension at `t` is at
most the tail `∑_{l > n} a l`, for `n ≥ m`. -/
private lemma dist_dyadicExtension_le {a : ℕ → ℝ} (ha : Summable a) {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded a x) {N m : ℕ}
    (hm : ∀ n ≥ m, ∀ k < N * 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) - x ((k : ℝ≥0) / 2 ^ n)| ≤ a n)
    {t : ℝ≥0} (ht : t < N) {n : ℕ} (hn : m ≤ n) :
    dist (x (dyadicFloor n t)) (dyadicExtension x t) ≤ ∑' l, a (l + (n + 1)) := by
  have hL : Tendsto (fun l ↦ x (dyadicFloor (l + n) t)) atTop (𝓝 (dyadicExtension x t)) :=
    (tendsto_add_atTop_iff_nat (f := fun l ↦ x (dyadicFloor l t)) n).mpr
      (tendsto_dyadicExtension ha hx t)
  have h := dist_le_tsum_of_dist_le_of_tendsto₀ _ (dist_dyadicFloor_add_succ_le hm ht hn)
    ((summable_nat_add_iff (n + 1)).mpr ha) hL
  simpa only [zero_add] using h

/-- If `t ≤ s + 2 ^ (-n)`, the level-`n` floor index of `t` is at most one more than that of `s`. -/
private lemma floor_mul_two_pow_le_add_one {s t : ℝ≥0} {n : ℕ} (h : t ≤ s + (2 ^ n)⁻¹) :
    ⌊t * 2 ^ n⌋₊ ≤ ⌊s * 2 ^ n⌋₊ + 1 := by
  have h2 : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
  calc ⌊t * 2 ^ n⌋₊ ≤ ⌊s * 2 ^ n + 1⌋₊ := by
        apply Nat.floor_le_floor
        calc t * 2 ^ n ≤ (s + (2 ^ n)⁻¹) * 2 ^ n := by gcongr
          _ = s * 2 ^ n + 1 := by rw [add_mul, inv_mul_cancel₀ h2]
    _ = ⌊s * 2 ^ n⌋₊ + 1 := Nat.floor_add_one zero_le

/-- The extension of `x` from the dyadic points is continuous. -/
theorem continuous_dyadicExtension {a : ℕ → ℝ} (ha : Summable a) {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded a x) : Continuous (dyadicExtension x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨m, hm⟩ := hx (⌊t⌋₊ + 2)
  have hT : Tendsto (fun n ↦ 2 * ∑' l, a (l + (n + 1)) + a n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∑' l, a (l + (n + 1))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat (f := fun i ↦ ∑' l, a (l + i)) 1).mpr (tendsto_sum_nat_add a)
    simpa using (h1.const_mul 2).add ha.tendsto_atTop_zero
  obtain ⟨n, hnε, hn⟩ := ((hT.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop m)).exists
  refine ⟨min ((2 : ℝ) ^ n)⁻¹ 1, by positivity, fun s hs ↦ ?_⟩
  rw [NNReal.dist_eq] at hs
  have hs1 : |(s : ℝ) - t| < ((2 : ℝ) ^ n)⁻¹ := hs.trans_le (min_le_left _ _)
  have hs2 : |(s : ℝ) - t| < 1 := hs.trans_le (min_le_right _ _)
  have ht1 : (t : ℝ) < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one t
  have htN : t < ((⌊t⌋₊ + 2 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  have hsN : s < ((⌊t⌋₊ + 2 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith [(abs_lt.mp hs2).2]
  have hfl : dist (x (dyadicFloor n s)) (x (dyadicFloor n t)) ≤ a n := by
    rw [Real.dist_eq]
    rcases le_total s t with hst | hts
    · have h' : t ≤ s + (2 ^ n)⁻¹ := by
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith [(abs_lt.mp hs1).1]
      rw [abs_sub_comm]
      exact abs_sub_le_of_adjacent hm hn (Nat.floor_le_floor (by gcongr))
        (floor_mul_two_pow_le_add_one h') (floor_mul_two_pow_lt htN n)
    · have h' : s ≤ t + (2 ^ n)⁻¹ := by
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith [(abs_lt.mp hs1).2]
      exact abs_sub_le_of_adjacent hm hn (Nat.floor_le_floor (by gcongr))
        (floor_mul_two_pow_le_add_one h') (floor_mul_two_pow_lt hsN n)
  have h1 := dist_dyadicExtension_le ha hx hm hsN hn
  have h2 := dist_dyadicExtension_le ha hx hm htN hn
  rw [dist_comm] at h1
  calc dist (dyadicExtension x s) (dyadicExtension x t)
      ≤ dist (dyadicExtension x s) (x (dyadicFloor n s)) +
          dist (x (dyadicFloor n s)) (x (dyadicFloor n t)) +
          dist (x (dyadicFloor n t)) (dyadicExtension x t) := dist_triangle4 _ _ _ _
    _ ≤ ∑' l, a (l + (n + 1)) + a n + ∑' l, a (l + (n + 1)) :=
        add_le_add (add_le_add h1 hfl) h2
    _ < ε := by linarith

/-- From level `n` on, the dyadic floor of the dyadic point `k / 2 ^ n` is the point itself. -/
theorem dyadicFloor_natCast_div {k n l : ℕ} (hl : n ≤ l) :
    dyadicFloor l ((k : ℝ≥0) / 2 ^ n) = (k : ℝ≥0) / 2 ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h2 : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
  have h : (k : ℝ≥0) / 2 ^ n * 2 ^ (n + j) = ((k * 2 ^ j : ℕ) : ℝ≥0) := by
    rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, div_mul_cancel₀ _ h2]
  rw [dyadicFloor, h, Nat.floor_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add,
    mul_div_mul_right _ _ (by positivity)]

/-- The extension agrees with `x` at every dyadic point `k / 2 ^ n`. -/
theorem dyadicExtension_natCast_div {a : ℕ → ℝ} (ha : Summable a) {x : ℝ≥0 → ℝ}
    (hx : DyadicIncrementsBounded a x) (k n : ℕ) :
    dyadicExtension x ((k : ℝ≥0) / 2 ^ n) = x ((k : ℝ≥0) / 2 ^ n) := by
  refine tendsto_nhds_unique (tendsto_dyadicExtension ha hx _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with l hl
  rw [dyadicFloor_natCast_div hl]

end AnalysisBase.Stochastic
