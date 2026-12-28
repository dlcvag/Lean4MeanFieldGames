/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The image and the multiplicity function of a Lipschitz map
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- **The image of a measurable set is measurable** (Evans–Gariepy, Lemma 3.2(i), p. 115): for
`f : ℝ^n → ℝ^m` Lipschitz, `n ≤ m` (the standing assumption of Section 3.3) and `A ⊆ ℝ^n`
`ℒⁿ`-measurable, `f(A)` is `Hⁿ`-measurable. The book's `Hⁿ` on `ℝ^m` is `μHE[n]`, and the
measurability proved is `NullMeasurableSet`, which is at least as strong as the book's Carathéodory
measurability (see `isCaratheodory_image_of_lipschitz`). It is stronger because `μHE[n]` is not
`σ`-finite on `ℝ^m` when `n < m`. -/
theorem nullMeasurableSet_image_of_lipschitz {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (f '' A) (μHE[n] : Measure (𝔼 m)) := by
  sorry

/-- **The image of a measurable set, in the book's sense** (Evans–Gariepy, Lemma 3.2(i), p. 115):
`f(A)` is measurable in the sense of Carathéodory for the outer measure `Hⁿ` on `ℝ^m`. -/
theorem isCaratheodory_image_of_lipschitz {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    MeasurableSet[(μHE[n] : Measure (𝔼 m)).toOuterMeasure.caratheodory] (f '' A) := by
  sorry

/-- **Measurability of the multiplicity function** (Evans–Gariepy, Lemma 3.2(ii), p. 115, and
Definition 3.7): for `f` Lipschitz, `n ≤ m` and `A ⊆ ℝ^n` `ℒⁿ`-measurable,
`y ↦ H⁰(A ∩ f⁻¹{y})` is `Hⁿ`-measurable on `ℝ^m`, as `AEMeasurable` for `μHE[n]` (the convention
of `aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz`). The book's
`H⁰` is counting measure, which is `μHE[0]` (Mathlib's `euclideanHausdorffMeasure_zero`, and
`Lp/HausdorffBasics.lean`). -/
theorem aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz
    {n m : ℕ} (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f)
    {A : Set (𝔼 n)} (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y : 𝔼 m => (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}))
      (μHE[n] : Measure (𝔼 m)) := by
  sorry

/-- **The multiplicity bound** (Evans–Gariepy, Lemma 3.2(iii), p. 115): for `f` Lipschitz with
constant `K`, `n ≤ m` and `A ⊆ ℝ^n` `ℒⁿ`-measurable,
`∫ H⁰(A ∩ f⁻¹{y}) dHⁿ(y) ≤ K^n ℒⁿ(A)`, both sides in `[0, ∞]`. There is no dimensional constant,
since `Hⁿ` is normalized to be `ℒⁿ` on `ℝⁿ` (`μHE[n]`, Evans–Gariepy, Theorem 2.5). -/
theorem lintegral_euclideanHausdorffMeasure_zero_inter_preimage_singleton_le {n m : ℕ}
    (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) ≤
      (K : ℝ≥0∞) ^ n * volume A := by
  sorry

end AnalysisBase.GeometricMeasure
