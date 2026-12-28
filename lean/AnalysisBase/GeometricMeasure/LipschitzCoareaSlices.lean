/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaSliceBound
import AnalysisBase.GeometricMeasure.CoareaSliceCases

/-!
# Slices of a Lebesgue measurable set by a Lipschitz map

Solution of the challenge `Challenges.AnalysisBase.GeometricMeasure.LipschitzCoareaSlices`:
Evans–Gariepy, Lemma 3.5 (printed pp. 128 to 131). The proof follows the book: the bound (⋆)
(`CoareaSliceBound`), Case 1 for compact sets (`CoareaSliceCompact`) and Cases 2 to 4
(`CoareaSliceCases`).

Deviations from the book's route. (1) In Case 3 the slice measures of the decreasing open sets
converge at every point where the first one is finite, which is a.e. by (⋆), so no subsequence is
taken (see `CoareaSliceCases`). (2) The book treats a measurable `A` through the four cases. Here
a Borel `W ⊇ A` with `ℒⁿ(W \ A) = 0` is chosen first, and (⋆) for `W \ A` makes its slices
`H^{n-m}`-null for a.e. `y`: so (i) and (ii) for `A` follow from the same statements for `W`, and
(i) for `W` is the Borel measurability of `W ∩ f⁻¹{y}`. (iii) is (⋆) itself for `A`, which needs
no measurability.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

/-- A set that is null measurable for a measure is measurable for the Carathéodory
construction of its outer measure. -/
theorem measurableSet_caratheodory_of_nullMeasurableSet {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : NullMeasurableSet s μ) :
    MeasurableSet[μ.toOuterMeasure.caratheodory] s := by
  obtain ⟨t, htm, hst⟩ := hs
  have h1 : MeasurableSet[μ.toOuterMeasure.caratheodory] t :=
    le_toOuterMeasure_caratheodory μ t htm
  have h2 : MeasurableSet[μ.toOuterMeasure.caratheodory] (t \ s) :=
    OuterMeasure.isCaratheodory_of_measure_eq_zero (m := μ.toOuterMeasure)
      (ae_eq_set.1 hst).2
  have h3 : MeasurableSet[μ.toOuterMeasure.caratheodory] (s \ t) :=
    OuterMeasure.isCaratheodory_of_measure_eq_zero (m := μ.toOuterMeasure)
      (ae_eq_set.1 hst).1
  have e : s = (t \ (t \ s)) ∪ (s \ t) := by
    ext x; by_cases hxt : x ∈ t <;> by_cases hxs : x ∈ s <;> simp [hxt, hxs]
  rw [e]
  exact (h1.diff h2).union h3

/-- A Borel superset of a null measurable set, with the same measure, and the slices of the
difference: `∀ᵐ y, H^{n-m}((W \ A) ∩ f⁻¹{y}) = 0`. -/
theorem exists_borel_superset_slices_null {n m : ℕ} (hmn : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), A ⊆ W ∧ MeasurableSet W ∧
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
        (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) ((W \ A) ∩ f ⁻¹' {y}) = 0 := by
  obtain ⟨W, hAW, hWm, hWA⟩ := hA.exists_measurable_superset_ae_eq
  exact ⟨W, hAW, hWm, ae_slice_eq_zero_of_volume_eq_zero hmn hf (ae_eq_set.1 hWA).1⟩

theorem slice_eq_sdiff {α β : Type*} (f : α → β) (A W : Set α) (hAW : A ⊆ W) (y : β) :
    A ∩ f ⁻¹' {y} = (W ∩ f ⁻¹' {y}) \ ((W \ A) ∩ f ⁻¹' {y}) := by
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨⟨hAW hx, hy⟩, fun h => h.1.2 hx⟩
  · rintro ⟨⟨hx', hy⟩, hn⟩
    exact ⟨by_contra fun hx => hn ⟨⟨hx', hx⟩, hy⟩, hy⟩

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
  obtain ⟨W, hAW, hWm, hnull⟩ := exists_borel_superset_slices_null hmn hf hA
  filter_upwards [hnull] with y hy
  rw [slice_eq_sdiff f A W hAW y]
  exact (hWm.inter (hf.continuous.measurable (measurableSet_singleton y))).nullMeasurableSet.diff
    (NullMeasurableSet.of_null hy)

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
  filter_upwards [ae_nullMeasurableSet_inter_preimage_singleton_of_lipschitz hmn hf hA] with y hy
  exact measurableSet_caratheodory_of_nullMeasurableSet hy

/-- **Measurability of the slice measure** (Evans–Gariepy, Lemma 3.5(ii), p. 128): for `f`
Lipschitz, `m ≤ n` and `A ⊆ ℝ^n` `ℒⁿ`-measurable, `y ↦ H^{n-m}(A ∩ f⁻¹{y})` is `ℒᵐ`-measurable,
as `AEMeasurable` for `volume` (the convention of the linear coarea formula). -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_of_lipschitz
    {n m : ℕ} (hmn : m ≤ n) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) => μHE[n - m] (A ∩ f ⁻¹' {y})) volume := by
  obtain ⟨W, hAW, hWm, hnull⟩ := exists_borel_superset_slices_null hmn hf hA
  refine (aemeasurable_slice_of_measurableSet hmn hf hWm).congr ?_
  filter_upwards [hnull] with y hy
  rw [slice_eq_sdiff f A W hAW y, measure_sdiff_null hy]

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
  obtain ⟨G, -, hGle, hGint⟩ := exists_measurable_slice_bound hmn hf A
  exact (lintegral_mono hGle).trans hGint

end AnalysisBase.GeometricMeasure
