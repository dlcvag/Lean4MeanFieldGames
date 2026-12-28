/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Decomposition of nonnegative measurable functions

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 1.12 (p. 19): if `f : X → [0, ∞]` is `μ`-measurable there are `μ`-measurable sets
`A_k` (`k = 1, 2, …`, not necessarily disjoint) with `f = ∑_{k ≥ 1} (1/k) χ_{A_k}`.

Here `f` is measurable for an arbitrary `MeasurableSpace` on `X`; the book's `μ`-measurable
functions are the case of the `σ`-algebra of `μ`-measurable sets. Indices are shifted by one
(`k + 1` for `k : ℕ`), and the proof is the book's greedy construction.
-/

namespace AnalysisBase.Lp

open Set Filter
open scoped ENNReal Topology

/-- **Decomposition of nonnegative measurable functions** (Evans–Gariepy, Theorem 1.12, p. 19).
A measurable `f : X → [0, ∞]` is `∑_{k ≥ 1} (1/k) χ_{A_k}` for suitable measurable sets `A_k`
(here indexed from `0`, with weight `1 / (k + 1)`). -/
theorem exists_measurableSet_eq_tsum_indicator {X : Type*} [MeasurableSpace X]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∃ A : ℕ → Set X, (∀ k, MeasurableSet (A k)) ∧
      ∀ x, f x = ∑' k : ℕ, (A k).indicator (fun _ => ((k : ℝ≥0∞) + 1)⁻¹) x := by
  -- the greedy partial sums
  obtain ⟨s, hs0, hsS⟩ : ∃ s : ℕ → X → ℝ≥0∞, (∀ x, s 0 x = 0) ∧ ∀ k x, s (k + 1) x =
      s k x + if ((k : ℝ≥0∞) + 1)⁻¹ + s k x ≤ f x then ((k : ℝ≥0∞) + 1)⁻¹ else 0 :=
    ⟨fun k => Nat.rec (fun _ => 0) (fun k sk x =>
      sk x + if ((k : ℝ≥0∞) + 1)⁻¹ + sk x ≤ f x then ((k : ℝ≥0∞) + 1)⁻¹ else 0) k,
      fun _ => rfl, fun _ _ => rfl⟩
  have hsm : ∀ k, Measurable (s k) := by
    intro k
    induction k with
    | zero => simp [funext hs0]
    | succ k ih =>
      have : s (k + 1) = fun x => s k x +
          if ((k : ℝ≥0∞) + 1)⁻¹ + s k x ≤ f x then ((k : ℝ≥0∞) + 1)⁻¹ else 0 :=
        funext (hsS k)
      rw [this]
      refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
      exact measurableSet_le (measurable_const.add ih) hf
  have hsle : ∀ k x, s k x ≤ f x := by
    intro k x
    induction k with
    | zero => simp [hs0]
    | succ k ih =>
      rw [hsS]
      split_ifs with h
      · rwa [add_comm]
      · simpa using ih
  refine ⟨fun k => {x | ((k : ℝ≥0∞) + 1)⁻¹ + s k x ≤ f x}, fun k => ?_, fun x => ?_⟩
  · exact measurableSet_le (measurable_const.add (hsm k)) hf
  · have hsum : ∀ n, ∑ k ∈ Finset.range n,
        ({x | ((k : ℝ≥0∞) + 1)⁻¹ + s k x ≤ f x} : Set X).indicator
          (fun _ => ((k : ℝ≥0∞) + 1)⁻¹) x = s n x := by
      intro n
      induction n with
      | zero => simp [hs0]
      | succ n ih => rw [Finset.sum_range_succ, ih, hsS, indicator_apply]; simp
    rw [ENNReal.tsum_eq_iSup_nat]
    simp_rw [hsum]
    refine le_antisymm ?_ (iSup_le fun n => hsle n x)
    by_contra hlt
    rw [not_le] at hlt
    set L : ℝ≥0∞ := ⨆ n, s n x with hL
    have hLtop : L ≠ ∞ := hlt.ne_top
    have hsL : ∀ n, s n x ≤ L := fun n => le_iSup (fun n => s n x) n
    -- eventually the greedy step is always taken
    have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ≥0∞) + 1)⁻¹ ≤ f x - L := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1) |>.congr
          fun n => by simp
      exact h1.eventually (ge_mem_nhds (tsub_pos_of_lt hlt))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hstep : ∀ n ≥ N, s (n + 1) x = s n x + ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n hn
      have hc : ((n : ℝ≥0∞) + 1)⁻¹ + s n x ≤ f x :=
        calc ((n : ℝ≥0∞) + 1)⁻¹ + s n x ≤ (f x - L) + L := add_le_add (hN n hn) (hsL n)
          _ = f x := tsub_add_cancel_of_le hlt.le
      rw [hsS]
      simp [hc]
    -- so the partial sums dominate the harmonic series from `N` on
    have hharm : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hlow : ∀ n ≥ N, ENNReal.ofReal ((∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) ≤ s n x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [hstep n hn, Finset.sum_range_succ]
        have hmono : (∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) ≤
            ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            fun i _ _ => by positivity
        calc ENNReal.ofReal (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) +
              1 / ((n : ℝ) + 1) - ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1))
            = ENNReal.ofReal ((∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) -
              ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) +
              ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              rw [← ENNReal.ofReal_add (sub_nonneg.2 hmono) (by positivity)]
              congr 1; ring
          _ ≤ s n x + ((n : ℝ≥0∞) + 1)⁻¹ := by
              gcongr
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              simp [ENNReal.ofReal_add, ENNReal.ofReal_natCast]
    obtain ⟨n, hn1, hn2⟩ := ((hharm.eventually_gt_atTop
      (L.toReal + ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1))).and
      (eventually_ge_atTop N)).exists
    have h5 := (ENNReal.ofReal_le_iff_le_toReal hLtop).1 ((hlow n hn2).trans (hsL n))
    linarith

end AnalysisBase.Lp
