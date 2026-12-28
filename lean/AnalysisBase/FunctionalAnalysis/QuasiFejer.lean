/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Quasi-Fejér sequences with divergent step sizes

For nonnegative real sequences with `E (n+1) + a n + λ n * b n ≤ E n + e n` and `∑ e n < ∞`:

* `AnalysisBase.FunctionalAnalysis.quasi_fejer_frequently`: `E n` converges, `∑ a n` and
  `∑ λ n * b n` converge, and if `∑ λ n = ∞` then `b n < δ` infinitely often for every `δ > 0`.
* `AnalysisBase.FunctionalAnalysis.quasi_fejer`: the same, with the last conclusion in the form
  `liminf b = 0`.
* `AnalysisBase.FunctionalAnalysis.stepsize_example`: the step sizes `λ n = (n+1)^(-q)`,
  `1 - 1/κ < q ≤ 1`, are not summable while `λ n ^ (κ/(κ-1))` is.

These are the sequence facts behind convergence proofs for iterative schemes with a summable
error. Adapted from a private formalization; the owner's records hold the source file and commit.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- The summability part of the quasi-Fejér lemma, with the last conclusion in the form
"`b_n < δ` for infinitely many `n`". -/
theorem quasi_fejer_frequently {E a b e lam : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (hlam : ∀ n, 0 < lam n)
    (h : ∀ n, E (n + 1) + a n + lam n * b n ≤ E n + e n) (hsum : Summable e) :
    (∃ L, Tendsto E atTop (𝓝 L)) ∧ Summable a ∧ Summable (fun n => lam n * b n) ∧
      (¬ Summable lam → ∀ δ > 0, ∃ᶠ n in atTop, b n < δ) := by
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, e i with hS
  have hSt : Tendsto S atTop (𝓝 (∑' i, e i)) := hsum.hasSum.tendsto_sum_nat
  -- the modified energy `E n - S n` is nonincreasing
  have hanti : Antitone (fun n => E n - S n) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hn := h n
    have hl : 0 ≤ lam n * b n := mul_nonneg (hlam n).le (hb n)
    simp only [hS, Finset.sum_range_succ]
    linarith [ha n]
  -- telescoped bound on the partial sums
  have htel : ∀ N, ∑ n ∈ Finset.range N, (a n + lam n * b n) ≤ (E 0 - S 0) - (E N - S N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hn := h N
      simp only [hS, Finset.sum_range_succ] at ih ⊢
      linarith
  have hSbd : ∀ N, S N ≤ ∑' i, e i + |∑' i, e i - S N| := fun N => by
    have := le_abs_self (S N - ∑' i, e i)
    rw [abs_sub_comm] at this
    linarith
  -- `S` is bounded, hence the partial sums are bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ N, |S N| ≤ B := by
    obtain ⟨B, hB⟩ := (hSt.abs).bddAbove_range
    exact ⟨B, fun N => hB ⟨N, rfl⟩⟩
  have hpart : ∀ N, ∑ n ∈ Finset.range N, (a n + lam n * b n) ≤ E 0 + B := by
    intro N
    have h1 := htel N
    have h2 := (abs_le.mp (hB N)).2
    have h3 : S 0 = 0 := by simp [hS]
    linarith [hE N]
  have hab : Summable (fun n => a n + lam n * b n) :=
    summable_of_sum_range_le (fun n => add_nonneg (ha n) (mul_nonneg (hlam n).le (hb n))) hpart
  have hsa : Summable a :=
    Summable.of_nonneg_of_le ha (fun n => le_add_of_nonneg_right
      (mul_nonneg (hlam n).le (hb n))) hab
  have hsb : Summable (fun n => lam n * b n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hlam n).le (hb n))
      (fun n => le_add_of_nonneg_left (ha n)) hab
  -- convergence of `E`
  have hbdd : BddBelow (Set.range fun n => E n - S n) :=
    ⟨-B, by
      rintro _ ⟨n, rfl⟩
      have := (abs_le.mp (hB n)).2
      change -B ≤ E n - S n
      linarith [hE n]⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  have hEt : Tendsto E atTop (𝓝 ((⨅ n, (E n - S n)) + ∑' i, e i)) := by
    have := hconv.add hSt
    simpa using this
  refine ⟨⟨_, hEt⟩, hsa, hsb, fun hdiv δ hδ => ?_⟩
  by_contra hnot
  rw [not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  have hshift : Summable (fun n => lam (n + N) * b (n + N)) := (summable_nat_add_iff N).mpr hsb
  have hcmp : Summable (fun n => lam (n + N) * δ) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hlam _).le hδ.le)
      (fun n => mul_le_mul_of_nonneg_left (not_lt.mp (hN (n + N) (Nat.le_add_left N n)))
        (hlam _).le) hshift
  have hl : Summable (fun n => lam (n + N)) := by
    have := hcmp.mul_right δ⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hδ.ne'] using this
  exact hdiv ((summable_nat_add_iff N).mp hl)

/-- Quasi-Fejér lemma, in the form `liminf b = 0`. -/
theorem quasi_fejer {E a b e lam : ℕ → ℝ} (hE : ∀ n, 0 ≤ E n) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (hlam : ∀ n, 0 < lam n)
    (h : ∀ n, E (n + 1) + a n + lam n * b n ≤ E n + e n) (hsum : Summable e) :
    (∃ L, Tendsto E atTop (𝓝 L)) ∧ Summable a ∧ Summable (fun n => lam n * b n) ∧
      (¬ Summable lam → Filter.liminf b atTop = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := quasi_fejer_frequently hE ha hb hlam h hsum
  refine ⟨h1, h2, h3, fun hdiv => ?_⟩
  have hfreq := h4 hdiv
  have hbdd : IsBoundedUnder (· ≥ ·) atTop b := isBoundedUnder_of ⟨0, fun n => hb n⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop b :=
    IsCoboundedUnder.of_frequently_le ((hfreq 1 one_pos).mono fun n hn => hn.le)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((hfreq δ hδ).mono fun n hn => hn.le) hbdd
  · exact le_liminf_of_le hcob (Eventually.of_forall hb)

private theorem summable_shift_rpow (p : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  have h := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h, Real.summable_nat_rpow]

/-- The step sizes `λ_n = (n+1)^(-q)`, `1 - 1/κ < q ≤ 1`, are not summable, while
their `κ' = κ / (κ - 1)` powers are (recall `1/κ' = 1 - 1/κ`). -/
theorem stepsize_example {κ q : ℝ} (hκ : 1 < κ) (hq : 1 - 1 / κ < q) (hq1 : q ≤ 1) :
    (¬ Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-q)) ∧
      Summable fun n : ℕ => (((n : ℝ) + 1) ^ (-q)) ^ (κ / (κ - 1)) := by
  have hκ1 : 0 < κ - 1 := by linarith
  have hκ0 : 0 < κ := by linarith
  constructor
  · rw [summable_shift_rpow]
    linarith
  · have e : ∀ n : ℕ, (((n : ℝ) + 1) ^ (-q)) ^ (κ / (κ - 1)) =
        ((n : ℝ) + 1) ^ (-q * (κ / (κ - 1))) := fun n => by
      rw [← Real.rpow_mul (by positivity)]
    simp only [e]
    rw [summable_shift_rpow]
    have h1 : (κ - 1) / κ < q := by
      have : (κ - 1) / κ = 1 - 1 / κ := by field_simp
      rw [this]
      exact hq
    have h2 : κ - 1 < q * κ := by
      rwa [div_lt_iff₀ hκ0] at h1
    have h3 : 1 < q * (κ / (κ - 1)) := by
      rw [← mul_div_assoc, lt_div_iff₀ hκ1]
      linarith
    linarith

end AnalysisBase.FunctionalAnalysis
