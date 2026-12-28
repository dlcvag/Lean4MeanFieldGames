/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Slices of a Lebesgue measurable set by a Lipschitz map
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

/-- **Slices of a measurable set** (Evans–Gariepy, Lemma 3.5(i), p. 128): for `f : ℝ^n → ℝ^m`
Lipschitz, `m ≤ n` and `A ⊆ ℝ^n` `ℒⁿ`-measurable, the slice `A ∩ f⁻¹{y}` is `H^{n-m}`-measurable
for `ℒᵐ`-a.e. `y`. The book's `H^{n-m}` is `μHE[n - m]`, and the measurability proved is
`NullMeasurableSet`, which is at least as strong as the book's Carathéodory measurability
(see `ae_isCaratheodory_inter_preimage_singleton_of_lipschitz`). -/
theorem ae_nullMeasurableSet_inter_preimage_singleton_of_lipschitz {n m : ℕ} (hmn : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      NullMeasurableSet (A ∩ f ⁻¹' {y})
        (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) := by
  sorry

/-- **Slices of a measurable set, in the book's sense** (Evans–Gariepy, Lemma 3.5(i), p. 128): the
slice `A ∩ f⁻¹{y}` is measurable in the sense of Carathéodory for the outer measure `H^{n-m}`,
for `ℒᵐ`-a.e. `y`. -/
theorem ae_isCaratheodory_inter_preimage_singleton_of_lipschitz {n m : ℕ} (hmn : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      MeasurableSet[(μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure.caratheodory]
        (A ∩ f ⁻¹' {y}) := by
  sorry

/-- **Measurability of the slice measure** (Evans–Gariepy, Lemma 3.5(ii), p. 128): for `f`
Lipschitz, `m ≤ n` and `A ⊆ ℝ^n` `ℒⁿ`-measurable, `y ↦ H^{n-m}(A ∩ f⁻¹{y})` is `ℒᵐ`-measurable,
as `AEMeasurable` for `volume` (the convention of the linear coarea formula). -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz
    {n m : ℕ} (hmn : m ≤ n) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) => μHE[n - m] (A ∩ f ⁻¹' {y})) volume := by
  sorry

/-- **The coarea inequality** (Evans–Gariepy, Lemma 3.5(iii), p. 128): for `f` Lipschitz with
constant `K`, `m ≤ n` and `A ⊆ ℝ^n` `ℒⁿ`-measurable,
`∫ H^{n-m}(A ∩ f⁻¹{y}) dy ≤ (α(n-m) α(m) / α(n)) K^m ℒⁿ(A)`, where `α(k)` is the volume of the
unit ball of `ℝ^k`. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_le {n m : ℕ} (hmn : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ y : EuclideanSpace ℝ (Fin m), μHE[n - m] (A ∩ f ⁻¹' {y}) ∂volume ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - m))) 1) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        (K : ℝ≥0∞) ^ m * volume A := by
  sorry

end AnalysisBase.GeometricMeasure
