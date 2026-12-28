/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.GeometricMeasure.LipschitzHausdorff
import AnalysisBase.GeometricMeasure.LipschitzCoareaSlices
import AnalysisBase.GeometricMeasure.LipschitzMultiplicityCubes

/-!
# The image and the multiplicity function of a Lipschitz map

Solution of the challenge `Challenges.AnalysisBase.GeometricMeasure.LipschitzMultiplicity`:
Evans–Gariepy, Lemma 3.2 (printed p. 115, proof pp. 115 to 116).

The proof follows the book. (i) `f(A)` is the image of a `σ`-compact set, which is Borel, plus a
set of `Hⁿ`-measure `0` (the book's step 1, with Theorem 1.8 giving the compact sets). (ii) and
(iii) count the cubes that meet the fibre (the book's steps 2 and 3).

Deviation from the book. The book's cubes have side `1/k`, and its monotone convergence theorem is
applied to a sequence that need not be monotone, since the families of cubes of side `1/k` are not
nested. Here the cubes have side `2^{-j}`, which are nested (`LipschitzMultiplicityCubes`), so the
counts increase with `j` and the monotone convergence theorem applies as the book says. The book
assumes `A` bounded in step 1 and passes to the union at the end; here `σ`-compact exhaustion of
the whole of `A` makes this unnecessary. The hypothesis `n ≤ m` is not used by the proof; it is
the book's standing assumption.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- A null measurable set in `ℝⁿ` contains countably many compact sets whose union has a null
difference with it (Evans–Gariepy, Theorem 1.8, as used in step 1 of Lemma 3.2). -/
theorem exists_isCompact_subset_ae {n : ℕ} {A : Set (𝔼 n)} (hA : NullMeasurableSet A volume) :
    ∃ C : ℕ × ℕ → Set (𝔼 n), (∀ p, IsCompact (C p)) ∧ (∀ p, C p ⊆ A) ∧
      volume (A \ ⋃ p, C p) = 0 := by
  obtain ⟨M, hMA, hM, hMeq⟩ := hA.exists_measurable_subset_ae_eq
  have hAM : volume (A \ M) = 0 := (ae_eq_set.1 hMeq).2
  have key : ∀ j i : ℕ, ∃ K : Set (𝔼 n), K ⊆ M ∩ Metric.closedBall 0 j ∧ IsCompact K ∧
      volume ((M ∩ Metric.closedBall 0 j) \ K) < (i : ℝ≥0∞)⁻¹ := by
    intro j i
    have hfin : volume (M ∩ Metric.closedBall (0 : 𝔼 n) j) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
    exact (hM.inter Metric.isClosed_closedBall.measurableSet).exists_isCompact_sdiff_lt hfin
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top i))
  choose K hKsub hKc hKlt using key
  refine ⟨fun p => K p.1 p.2, fun p => hKc _ _, fun p => ?_, ?_⟩
  · exact (hKsub p.1 p.2).trans (inter_subset_left.trans hMA)
  · have hj : ∀ j : ℕ,
        volume ((M ∩ Metric.closedBall (0 : 𝔼 n) j) \ ⋃ p : ℕ × ℕ, K p.1 p.2) = 0 := by
      intro j
      have h : ∀ i : ℕ, volume ((M ∩ Metric.closedBall (0 : 𝔼 n) j) \ ⋃ p : ℕ × ℕ, K p.1 p.2) ≤
          (i : ℝ≥0∞)⁻¹ := fun i =>
        ((measure_mono (sdiff_subset_sdiff_right
          (subset_iUnion (fun p : ℕ × ℕ => K p.1 p.2) (j, i)))).trans (hKlt j i).le)
      exact le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero h) bot_le
    have hsub : A \ ⋃ p : ℕ × ℕ, K p.1 p.2 ⊆ (A \ M) ∪
        ⋃ j : ℕ, ((M ∩ Metric.closedBall (0 : 𝔼 n) j) \ ⋃ p : ℕ × ℕ, K p.1 p.2) := by
      intro x hx
      by_cases hxM : x ∈ M
      · right
        obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
        exact mem_iUnion.2 ⟨j, ⟨hxM, by simpa using hj⟩, hx.2⟩
      · exact Or.inl ⟨hx.1, hxM⟩
    refine measure_mono_null hsub ?_
    exact (measure_union_null hAM (measure_iUnion_null hj))

/-- A Lipschitz map increases `Hⁿ` of a set by at most the factor `Kⁿ`, with `Hⁿ = ℒⁿ` on the
domain. -/
theorem euclideanHausdorffMeasure_image_le_pow_mul_volume {n m : ℕ} {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) (s : Set (𝔼 n)) :
    (μHE[n] : Measure (𝔼 m)) (f '' s) ≤ (K : ℝ≥0∞) ^ n * volume s := by
  have h := euclideanHausdorffMeasure_image_le_of_lipschitzOnWith
    (hf.lipschitzOnWith (s := s)) n
  rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h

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
  -- The proof does not use `n ≤ m`, the book's standing assumption; this keeps the signature.
  have _ := hnm
  obtain ⟨C, hCc, hCA, hnull⟩ := exists_isCompact_subset_ae hA
  have hsub : (⋃ p, C p) ⊆ A := iUnion_subset hCA
  have e : f '' A = (⋃ p, f '' C p) ∪ f '' (A \ ⋃ p, C p) := by
    rw [← image_iUnion, ← image_union, union_sdiff_cancel hsub]
  rw [e]
  refine NullMeasurableSet.union ?_ (NullMeasurableSet.of_null ?_)
  · exact (MeasurableSet.iUnion fun p =>
      ((hCc p).image hf.continuous).isClosed.measurableSet).nullMeasurableSet
  · refine le_antisymm ?_ bot_le
    refine (euclideanHausdorffMeasure_image_le_pow_mul_volume hf _).trans ?_
    rw [hnull, mul_zero]

/-- **The image of a measurable set, in the book's sense** (Evans–Gariepy, Lemma 3.2(i), p. 115):
`f(A)` is measurable in the sense of Carathéodory for the outer measure `Hⁿ` on `ℝ^m`. -/
theorem isCaratheodory_image_of_lipschitz {n m : ℕ} (hnm : n ≤ m)
    {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    MeasurableSet[(μHE[n] : Measure (𝔼 m)).toOuterMeasure.caratheodory] (f '' A) :=
  measurableSet_caratheodory_of_nullMeasurableSet
    (nullMeasurableSet_image_of_lipschitz hnm hf hA)

/-- The number of dyadic cubes of side `2^{-j}` that contain a point of the fibre `A ∩ f⁻¹{y}`
(the book's `g_k(y)`), written as the sum of the indicators of the sets `f(A ∩ Q)`. -/
noncomputable def cubeCount {n m : ℕ} (f : 𝔼 n → 𝔼 m) (A : Set (𝔼 n)) (j : ℕ) (y : 𝔼 m) :
    ℝ≥0∞ :=
  ∑' c : Fin n → ℤ, (f '' (A ∩ {x | cubeIdx j x = c})).indicator (fun _ => (1 : ℝ≥0∞)) y

open Classical in
theorem cubeCount_eq {n m : ℕ} (f : 𝔼 n → 𝔼 m) (A : Set (𝔼 n)) (j : ℕ) (y : 𝔼 m) :
    cubeCount f A j y = ((cubeIdx j '' (A ∩ f ⁻¹' {y})).encard : ℝ≥0∞) := by
  unfold cubeCount
  have h : ∀ c : Fin n → ℤ,
      (f '' (A ∩ {x | cubeIdx j x = c})).indicator (fun _ => (1 : ℝ≥0∞)) y =
        (cubeIdx j '' (A ∩ f ⁻¹' {y})).indicator (fun _ => (1 : ℝ≥0∞)) c := by
    intro c
    simp only [Set.indicator_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨x, ⟨hxA, hxc⟩, rfl⟩
      exact ⟨x, ⟨hxA, rfl⟩, hxc⟩
    · rintro ⟨x, ⟨hxA, hxy⟩, hxc⟩
      exact ⟨x, ⟨hxA, hxc⟩, hxy⟩
  simp_rw [h]
  rw [← tsum_subtype (cubeIdx j '' (A ∩ f ⁻¹' {y})) (fun _ => (1 : ℝ≥0∞))]
  exact ENNReal.tsum_set_one _

theorem monotone_cubeCount {n m : ℕ} (f : 𝔼 n → 𝔼 m) (A : Set (𝔼 n)) (y : 𝔼 m) :
    Monotone fun j => cubeCount f A j y := by
  refine monotone_nat_of_le_succ fun j => ?_
  simp only [cubeCount_eq]
  exact ENat.toENNReal_le.2 (encard_image_cubeIdx_le_succ j _)

theorem euclideanHausdorffMeasure_zero_inter_preimage_eq_iSup {n m : ℕ} (f : 𝔼 n → 𝔼 m)
    (A : Set (𝔼 n)) (y : 𝔼 m) :
    (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) = ⨆ j : ℕ, cubeCount f A j y := by
  simp only [cubeCount_eq]
  rw [euclideanHausdorffMeasure_zero_apply]
  exact encard_eq_iSup_encard_image_cubeIdx' _

theorem aemeasurable_cubeCount {n m : ℕ} (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set (𝔼 n)} (hA : NullMeasurableSet A volume) (j : ℕ) :
    AEMeasurable (cubeCount f A j) (μHE[n] : Measure (𝔼 m)) := by
  unfold cubeCount
  refine AEMeasurable.tsum fun c => ?_
  exact aemeasurable_const.indicator₀ (nullMeasurableSet_image_of_lipschitz hnm hf
    (hA.inter (measurableSet_cubeIdx_eq j c).nullMeasurableSet))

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
  simp_rw [euclideanHausdorffMeasure_zero_inter_preimage_eq_iSup]
  exact AEMeasurable.iSup fun j => aemeasurable_cubeCount hnm hf hA j

/-- **The multiplicity bound** (Evans–Gariepy, Lemma 3.2(iii), p. 115): for `f` Lipschitz with
constant `K`, `n ≤ m` and `A ⊆ ℝ^n` `ℒⁿ`-measurable,
`∫ H⁰(A ∩ f⁻¹{y}) dHⁿ(y) ≤ K^n ℒⁿ(A)`, both sides in `[0, ∞]`. There is no dimensional constant,
since `Hⁿ` is normalized to be `ℒⁿ` on `ℝⁿ` (`μHE[n]`, Evans–Gariepy, Theorem 2.5). -/
theorem lintegral_euclideanHausdorffMeasure_zero_inter_preimage_singleton_le {n m : ℕ}
    (hnm : n ≤ m) {f : 𝔼 n → 𝔼 m} {K : ℝ≥0} (hf : LipschitzWith K f) {A : Set (𝔼 n)}
    (hA : NullMeasurableSet A volume) :
    ∫⁻ y : 𝔼 m, (μHE[0] : Measure (𝔼 n)) (A ∩ f ⁻¹' {y}) ∂(μHE[n] : Measure (𝔼 m)) ≤
      (K : ℝ≥0∞) ^ n * volume A := by
  simp_rw [euclideanHausdorffMeasure_zero_inter_preimage_eq_iSup]
  rw [lintegral_iSup' (fun j => aemeasurable_cubeCount hnm hf hA j)
    (ae_of_all _ fun y => monotone_cubeCount f A y)]
  refine iSup_le fun j => ?_
  have hQ : ∀ c : Fin n → ℤ, NullMeasurableSet (A ∩ {x | cubeIdx j x = c}) volume :=
    fun c => hA.inter (measurableSet_cubeIdx_eq j c).nullMeasurableSet
  have h1 : ∫⁻ y, cubeCount f A j y ∂(μHE[n] : Measure (𝔼 m)) =
      ∑' c : Fin n → ℤ, (μHE[n] : Measure (𝔼 m)) (f '' (A ∩ {x | cubeIdx j x = c})) := by
    unfold cubeCount
    rw [lintegral_tsum fun c => aemeasurable_const.indicator₀
      (nullMeasurableSet_image_of_lipschitz hnm hf (hQ c))]
    refine tsum_congr fun c => ?_
    rw [lintegral_indicator_const₀ (nullMeasurableSet_image_of_lipschitz hnm hf (hQ c)), one_mul]
  have h2 : ∑' c : Fin n → ℤ, volume (A ∩ {x | cubeIdx j x = c}) = volume A := by
    rw [← measure_iUnion₀ (fun c d hcd =>
      ((pairwise_disjoint_cubeIdx j hcd).mono inter_subset_right inter_subset_right).aedisjoint)
      hQ, ← inter_iUnion, iUnion_cubeIdx, inter_univ]
  rw [h1]
  calc ∑' c : Fin n → ℤ, (μHE[n] : Measure (𝔼 m)) (f '' (A ∩ {x | cubeIdx j x = c}))
      ≤ ∑' c : Fin n → ℤ, (K : ℝ≥0∞) ^ n * volume (A ∩ {x | cubeIdx j x = c}) :=
        ENNReal.tsum_le_tsum fun c => euclideanHausdorffMeasure_image_le_pow_mul_volume hf _
    _ = (K : ℝ≥0∞) ^ n * volume A := by rw [ENNReal.tsum_mul_left, h2]

end AnalysisBase.GeometricMeasure
