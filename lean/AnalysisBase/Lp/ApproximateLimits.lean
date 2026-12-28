/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Lp.Approximate

/-!
# Approximate limits

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Definition 1.27 and Theorem 1.36 (p. 56–57).

* `AnalysisBase.Lp.HasApproxLimit f x l` (Definition 1.27): `l ∈ ℝ^m` is the approximate limit of
  `f : ℝ^n → ℝ^m` as `y → x`, i.e. for each `ε > 0` the set `{|f - l| ≥ ε}` has density `0` at
  `x` with respect to Lebesgue measure and closed balls `B(x, r)`.
* `AnalysisBase.Lp.HasApproxLimit.unique` (Theorem 1.36): an approximate limit, if it exists, is
  unique.

Both `ℝ^n` and `ℝ^m` carry the Euclidean norm, and `ℒⁿ` is `MeasureTheory.volume`. No
measurability of `f` is needed (Mathlib's measure of a non-measurable set is the outer measure).
-/

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-- **Uniqueness of approximate limits** (Evans–Gariepy, Theorem 1.36, p. 57). -/
theorem HasApproxLimit.unique {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {l l' : EuclideanSpace ℝ (Fin m)}
    (h : HasApproxLimit f x l) (h' : HasApproxLimit f x l') : l = l' := by
  by_contra hne
  have hpos : 0 < ‖l - l'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set ε : ℝ := ‖l - l'‖ / 3 with hε
  have hε0 : 0 < ε := by positivity
  have hsum := (h ε hε0).add (h' ε hε0)
  have hge : ∀ᶠ r : ℝ in 𝓝[>] 0, (1 : ℝ≥0∞) ≤
      volume (closedBall x r ∩ {y | ε ≤ ‖f y - l‖}) / volume (closedBall x r) +
      volume (closedBall x r ∩ {y | ε ≤ ‖f y - l'‖}) / volume (closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have h0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr').ne'
    have htop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hsub : closedBall x r ⊆ (closedBall x r ∩ {y | ε ≤ ‖f y - l‖}) ∪
        (closedBall x r ∩ {y | ε ≤ ‖f y - l'‖}) := by
      intro y hy
      by_contra hcon
      simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, not_or, not_and, not_le] at hcon
      have h1 := hcon.1 hy
      have h2 := hcon.2 hy
      have : ‖l - l'‖ ≤ ‖f y - l‖ + ‖f y - l'‖ := by
        calc ‖l - l'‖ = ‖(f y - l') - (f y - l)‖ := by congr 1; abel
          _ ≤ ‖f y - l'‖ + ‖f y - l‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    rw [← ENNReal.add_div]
    calc (1 : ℝ≥0∞) = volume (closedBall x r) / volume (closedBall x r) :=
          (ENNReal.div_self h0 htop).symm
      _ ≤ _ := by
          gcongr
          exact (measure_mono hsub).trans (measure_union_le _ _)
  have := ge_of_tendsto hsum hge
  simp at this

end AnalysisBase.Lp
