/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Coincidence of an outer measure with its metric outer measure

A. Friedman, *Foundations of Modern Analysis* (1982), Section 1.9, printed pp. 20–22. Let `𝒦` be a
class of subsets of a metric space `X` and `λ : 𝒦 → [0, ∞]`. The outer measure `μ*` of (1.4.1) is
`μ* A = inf ∑ λ (E k)` over sequences `E k ∈ 𝒦` covering `A`, and the metric outer measure `μ₀*` of
Theorem 1.9.1 is `lim_n μₙ* A`, where `μₙ*` is built in the same way from the class `𝒦ₙ` of sets of
`𝒦` of diameter at most `1/n`. Theorem 1.9.2 says that `μ*` and `μ₀*` coincide as soon as every
`A ∈ 𝒦` can, for every `ε > 0` and `n`, be covered by sets of `𝒦ₙ` of total `λ`-value at most
`λ A + ε`.

In Mathlib the data `(𝒦, λ)` is encoded as the single function `m : Set X → ℝ≥0∞` equal to `λ` on
`𝒦` and to `∞` outside `𝒦`, written `fun A => ⨅ _ : A ∈ 𝒦, lam A`. Then `μ*` is
`MeasureTheory.OuterMeasure.boundedBy m`, `μₙ*` is `OuterMeasure.mkMetric'.pre m n⁻¹`, and `μ₀*`
is `OuterMeasure.mkMetric' m`, the supremum of `mkMetric'.pre m r` over `r > 0`. Mathlib proves
Theorem 1.9.1 as `OuterMeasure.mkMetric'_isMetric`.

* `AnalysisBase.Lp.mkMetric'_eq_boundedBy_of_cover`: the theorem for a general set function `m`.
* `AnalysisBase.Lp.mkMetric'_eq_boundedBy_of_class_cover` (**Theorem 1.9.2**): the statement with
  the class `𝒦` and the set function `λ`, as in the book.

Departures from the book. The book's standing assumptions (`∅ ∈ 𝒦`, `λ ∅ = 0`, each `𝒦ₙ` a
sequential covering class) are not needed: Mathlib's `boundedBy` gives the empty set the cost `0`,
and an infimum over an empty family of covers is `∞`. The space may be an extended metric space,
and diameters are the extended diameters `Metric.ediam`. The proof follows the book: each set of an
almost optimal cover of `A` is replaced by a cover by small sets, with errors `ε / 2 ^ j`.
-/

namespace AnalysisBase.Lp

open MeasureTheory MeasureTheory.OuterMeasure Set
open scoped ENNReal NNReal

/-- Friedman's Theorem 1.9.2 for a general set function `m : Set X → ℝ≥0∞` (the book's `λ`
extended by `∞` outside the class `𝒦`). If every set `A` with `m A ≠ ∞` can, for every `ε > 0` and
every `r > 0`, be covered by a sequence of sets of diameter at most `r` with
`∑ m (E k) ≤ m A + ε`, then the outer measure `boundedBy m` coincides with the metric outer measure
`mkMetric' m`. -/
theorem mkMetric'_eq_boundedBy_of_cover {X : Type*} [EMetricSpace X] (m : Set X → ℝ≥0∞)
    (hm : ∀ A : Set X, m A ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε → ∀ r : ℝ≥0∞, 0 < r →
      ∃ E : ℕ → Set X, A ⊆ ⋃ k, E k ∧ (∀ k, Metric.ediam (E k) ≤ r) ∧
        ∑' k, m (E k) ≤ m A + ε) :
    mkMetric' m = boundedBy m := by
  refine le_antisymm (iSup₂_le fun r hr => ?_) ?_
  · intro s
    rw [boundedBy_apply]
    refine le_iInf₂ fun t hts => ?_
    set S : ℝ≥0∞ := ∑' n, ⨆ _ : (t n).Nonempty, m (t n) with hS
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hSlt => ?_
    obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable
      (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
    have hex : ∀ n, ∃ E : ℕ → Set X, t n ⊆ ⋃ k, E k ∧ (∀ k, Metric.ediam (E k) ≤ r) ∧
        ∑' k, mkMetric'.pre m r (E k) ≤ (⨆ _ : (t n).Nonempty, m (t n)) + ε' n := by
      intro n
      rcases (t n).eq_empty_or_nonempty with h | h
      · refine ⟨fun _ => ∅, by simp [h], fun k => by simp, ?_⟩
        simp
      · have hle : m (t n) ≤ S := by
          have := ENNReal.le_tsum (f := fun n => ⨆ _ : (t n).Nonempty, m (t n)) n
          simpa [h] using this
        have hne : m (t n) ≠ ∞ := ne_top_of_le_ne_top hSlt.ne hle
        obtain ⟨E, hE1, hE2, hE3⟩ := hm (t n) hne (ε' n) (by exact_mod_cast hε'pos n) r hr
        refine ⟨E, hE1, hE2, ?_⟩
        calc ∑' k, mkMetric'.pre m r (E k) ≤ ∑' k, m (E k) :=
              ENNReal.tsum_le_tsum fun k => mkMetric'.pre_le (hE2 k)
          _ ≤ m (t n) + ε' n := hE3
          _ = (⨆ _ : (t n).Nonempty, m (t n)) + ε' n := by simp [h]
    choose E hE1 hE2 hE3 using hex
    calc mkMetric'.pre m r s
        ≤ mkMetric'.pre m r (⋃ n, ⋃ k, E n k) := by
          exact measure_mono (hts.trans (iUnion_mono fun n => hE1 n))
      _ ≤ ∑' n, mkMetric'.pre m r (⋃ k, E n k) := measure_iUnion_le _
      _ ≤ ∑' n, ∑' k, mkMetric'.pre m r (E n k) :=
          ENNReal.tsum_le_tsum fun n => measure_iUnion_le _
      _ ≤ ∑' n, ((⨆ _ : (t n).Nonempty, m (t n)) + ε' n) := ENNReal.tsum_le_tsum hE3
      _ = S + ∑' n, (ε' n : ℝ≥0∞) := ENNReal.tsum_add
      _ ≤ S + ε := by gcongr
  · refine le_iSup₂_of_le 1 one_pos ?_
    exact mkMetric'.le_pre.2 fun s _ => boundedBy_le s

/-- **Coincidence of the outer measure and its metric outer measure** (Friedman, Theorem 1.9.2).
Let `𝒦` be a class of subsets of a metric space `X` and `lam : Set X → [0, ∞]` a set function (the
book's `λ`, of which only the values on `𝒦` matter). Assume that for every `A ∈ 𝒦`, every `ε > 0`
and every `n ≥ 1` there are `E k ∈ 𝒦` of diameter at most `1/n` covering `A` with
`∑ λ (E k) ≤ λ A + ε`. Then the outer measure `μ*` of (1.4.1), which is `boundedBy m` for the set
function `m` equal to `lam` on `𝒦` and to `∞` elsewhere, coincides with the metric outer measure
`μ₀*`, which is `mkMetric' m`. -/
theorem mkMetric'_eq_boundedBy_of_class_cover {X : Type*} [EMetricSpace X] (𝒦 : Set (Set X))
    (lam : Set X → ℝ≥0∞)
    (h : ∀ A ∈ 𝒦, ∀ ε : ℝ≥0∞, 0 < ε → ∀ n : ℕ, 0 < n →
      ∃ E : ℕ → Set X, (∀ k, E k ∈ 𝒦) ∧ (∀ k, Metric.ediam (E k) ≤ (n : ℝ≥0∞)⁻¹) ∧
        A ⊆ ⋃ k, E k ∧ ∑' k, lam (E k) ≤ lam A + ε) :
    mkMetric' (fun A => ⨅ _ : A ∈ 𝒦, lam A) = boundedBy (fun A => ⨅ _ : A ∈ 𝒦, lam A) := by
  have hc : ∀ B ∈ 𝒦, (⨅ _ : B ∈ 𝒦, lam B) = lam B := fun B hB => by simp [hB]
  refine mkMetric'_eq_boundedBy_of_cover _ fun A hA ε hε r hr => ?_
  have hA𝒦 : A ∈ 𝒦 := by
    by_contra hn
    exact hA (by simp [hn])
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp at hn
    · exact h0
  obtain ⟨E, hE𝒦, hEd, hEc, hEs⟩ := h A hA𝒦 ε hε n hnpos
  refine ⟨E, hEc, fun k => (hEd k).trans hn.le, ?_⟩
  calc ∑' k, (⨅ _ : E k ∈ 𝒦, lam (E k)) = ∑' k, lam (E k) :=
        tsum_congr fun k => hc _ (hE𝒦 k)
    _ ≤ lam A + ε := hEs
    _ = (⨅ _ : A ∈ 𝒦, lam A) + ε := by rw [hc A hA𝒦]

end AnalysisBase.Lp
