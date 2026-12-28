/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Elementary properties of Hausdorff measure

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Section 2.1.

* Lemma 2.1 (p. 85), `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero`: if the
  `δ`-approximating Hausdorff content `H^s_δ(A)` vanishes for some `δ`, then `H^s(A) = 0`.
* Theorem 2.2(i) (p. 84), `AnalysisBase.Lp.hausdorffMeasure_zero_eq_count`: `H^0` is counting
  measure. (Parts (ii), (iv), (v) are Mathlib's `hausdorffMeasure_real`,
  `Measure.hausdorffMeasure_smul₀`, `Isometry.hausdorffMeasure_image`; part (iii) is Mathlib's
  `Real.hausdorffMeasure_of_finrank_lt`.)

Normalisation: Mathlib's `MeasureTheory.Measure.hausdorffMeasure d` (`μH[d]`) is built from the
gauge `diam ^ d`, without the book's factor `α(s) / 2^s`. A positive constant factor changes
neither the vanishing of `H^s_δ(A)` nor that of `H^s(A)`, so Lemma 2.1 is unaffected. The content
`H^s_δ(A)` is written out as the infimum over countable covers by sets of diameter `≤ δ`, exactly
as in Mathlib's `hausdorffMeasure_apply`, which this file unfolds.
-/

namespace AnalysisBase.Lp

open MeasureTheory Measure Set
open scoped ENNReal NNReal

/-- **Lemma 2.1** (Evans–Gariepy, p. 85). Let `A` be a subset of an extended metric space and
`s ≥ 0`. If the `δ`-content `H^s_δ(A) = inf {∑ diam (C_j)^s | A ⊆ ⋃ C_j, diam C_j ≤ δ}` is `0`
for some `δ`, then `H^s(A) = 0`. (The book takes `0 < δ < ∞` in `ℝ^n`; neither restriction on
`δ` is needed, and the space may be any extended metric space with its Borel `σ`-algebra. The
normalisation is Mathlib's, see the module docstring.) -/
theorem hausdorffMeasure_eq_zero_of_content_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) {A : Set X} {δ : ℝ≥0∞}
    (h : ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s = 0) :
    μH[s] A = 0 := by
  rw [hausdorffMeasure_apply]
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => ?_) zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  set ρ : ℝ≥0∞ := min r 1 with hρ
  have hρ0 : 0 < ρ := lt_min hr one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρs : 0 < ρ ^ s := ENNReal.rpow_pos hρ0 (ne_of_lt (lt_of_le_of_lt hρ1 ENNReal.one_lt_top))
  have hη : 0 < min (ε : ℝ≥0∞) (ρ ^ s) := lt_min (by exact_mod_cast hε) hρs
  obtain ⟨t, ht, hδt, hsum⟩ : ∃ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ δ),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s < min (ε : ℝ≥0∞) (ρ ^ s) := by
    have := h ▸ hη
    simpa only [iInf_lt_iff, exists_prop] using this
  have hdiam : ∀ n, Metric.ediam (t n) ≤ r := by
    intro n
    by_contra hcon
    rw [not_le] at hcon
    have hne : (t n).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hcon
    have h1 : ρ ^ s ≤ Metric.ediam (t n) ^ s :=
      ENNReal.rpow_le_rpow ((min_le_left _ _).trans hcon.le) hs
    have h2 : Metric.ediam (t n) ^ s ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
      refine le_trans ?_ (ENNReal.le_tsum n)
      simp [hne]
    exact absurd (lt_of_le_of_lt (h1.trans h2) (hsum.trans_le (min_le_right _ _)))
      (lt_irrefl _)
  calc ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s
      ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s :=
        iInf₂_le_of_le t ht (iInf_le_of_le hdiam le_rfl)
    _ ≤ ε := (hsum.trans_le (min_le_left _ _)).le

/-- `μH[0]` of a finite set is its cardinality (the book's `α(0) = 1`, so `H^0({a}) = 1`). -/
theorem hausdorffMeasure_zero_finset {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (t : Finset X) : μH[0] (t : Set X) = t.card := by
  have h := measure_biUnion_finset (μ := (μH[0] : Measure X)) (s := t) (f := fun x => ({x} : Set X))
    (fun x _ y _ hxy => by simpa [Function.onFun] using hxy) (fun x _ => measurableSet_singleton x)
  simp only [hausdorffMeasure_zero_singleton, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have e : (⋃ b ∈ t, ({b} : Set X)) = (t : Set X) := by ext; simp
  rwa [e] at h

/-- **Theorem 2.2(i)** (Evans–Gariepy, p. 84): `H^0` is counting measure, `μH[0] = Measure.count`.
(Stated for any extended metric space with its Borel `σ`-algebra; the book has `ℝ^n`, and
Mathlib's normalisation of `H^0` agrees with the book's since `α(0) = 1`.) -/
theorem hausdorffMeasure_zero_eq_count {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (μH[0] : Measure X) = Measure.count := by
  refine Measure.ext fun A _ => ?_
  by_cases hA : A.Finite
  · rw [Measure.count_apply_finite A hA]
    have := hausdorffMeasure_zero_finset hA.toFinset
    simpa using this
  · rw [Measure.count_apply_infinite hA]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
    obtain ⟨t, htA, htN⟩ := Set.Infinite.exists_subset_card_eq hA N
    calc (r : ℝ≥0∞) ≤ N := by exact_mod_cast hN
      _ = μH[0] (t : Set X) := by rw [hausdorffMeasure_zero_finset, htN]
      _ ≤ μH[0] A := measure_mono htA

/-- **Theorem 2.2(iii)** (Evans–Gariepy, p. 84): `H^s ≡ 0` on `ℝ^n` for `s > n`. This is
Mathlib's `Real.hausdorffMeasure_of_finrank_lt` restated for `EuclideanSpace ℝ (Fin n)`. -/
theorem hausdorffMeasure_eq_zero_of_lt {n : ℕ} {s : ℝ} (h : (n : ℝ) < s) :
    (μH[s] : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
  Real.hausdorffMeasure_of_finrank_lt (by simpa using h)

end AnalysisBase.Lp
