/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaSliceBound
import AnalysisBase.GeometricMeasure.CoareaSliceCompact

/-!
# Cases 2 to 4 of Evans–Gariepy, Lemma 3.5

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 3.5, proof, Cases 2 to 4 (printed pp. 130 to 131). Write `H` for `μHE[n - m]` on `ℝⁿ`,
the book's `H^{n-m}`, and `S_y(A) = A ∩ f⁻¹{y}`.

* Case 1 (`CoareaSliceCompact`): for `K` compact, `y ↦ H(S_y K)` is Borel.
* Case 2, `measurable_slice_of_isOpen`: for `U` open, `U` is an increasing union of compact sets
  `Kⱼ`, and `H(S_y U) = ⨆ⱼ H(S_y Kⱼ)`.
* Case 3, `aemeasurable_slice_of_measurableSet_of_finite`: for `W` measurable of finite measure,
  take open `Vⱼ ⊇ W` decreasing with `ℒⁿ(⋂ Vⱼ \ W) = 0`. By the bound (⋆) for the null set
  `⋂ Vⱼ \ W` and for `V₀`, for a.e. `y` the slice of `W` and the slice of `⋂ Vⱼ` have the same
  measure, which is finite.

  *Deviation from the printed proof.* The book proves a.e. convergence of a subsequence of the
  slice measures of the `Vⱼ`. Here the slice measures of the `Vⱼ` decrease, so they converge at
  every `y` where `H(S_y V₀) < ∞`, which holds a.e. by (⋆); no subsequence is needed.
* Case 4, `aemeasurable_slice_of_measurableSet`: for `W` measurable, exhaust `W` by
  `W ∩ closedBall 0 k`.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Filter Metric
open scoped ENNReal NNReal Topology

variable {n m : ℕ}

theorem measurable_slice_of_isCompact {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (K ∩ f ⁻¹' {y}) := by
  have h := measurable_hausdorffMeasure_inter_preimage_singleton_of_isCompact
    (d := ((n - m : ℕ) : ℝ)) (Nat.cast_nonneg _) hK hf
  simp only [euclideanHausdorffMeasure_eq_smul]
  exact h.const_mul _

/-- **Case 2 of Lemma 3.5**: for `U` open, `y ↦ H^{n-m}(U ∩ f⁻¹{y})` is Borel measurable. -/
theorem measurable_slice_of_isOpen {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (U ∩ f ⁻¹' {y}) := by
  obtain ⟨F, hFc, hFU, hFeq, hFmono⟩ := hU.exists_iUnion_isClosed
  set Kc : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => F j ∩ closedBall 0 j with hKc_def
  have hKc : ∀ j, IsCompact (Kc j) := fun j =>
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) j).inter_left (hFc j)
  have hKm : Monotone Kc := fun i j hij =>
    inter_subset_inter (hFmono hij) (closedBall_subset_closedBall (by exact_mod_cast hij))
  have hKU : U = ⋃ j, Kc j := by
    apply Subset.antisymm
    · intro x hx
      rw [← hFeq] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine mem_iUnion.2 ⟨max j N, hFmono (le_max_left _ _) hj, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact hN.trans (by exact_mod_cast le_max_right j N)
    · exact iUnion_subset fun j => inter_subset_left.trans (hFU j)
  have h : (fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (U ∩ f ⁻¹' {y})) =
      fun y => ⨆ j, (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (Kc j ∩ f ⁻¹' {y}) := by
    funext y
    rw [hKU, iUnion_inter]
    exact Monotone.measure_iUnion fun i j hij => inter_subset_inter_left _ (hKm hij)
  rw [h]
  exact Measurable.iSup fun j => measurable_slice_of_isCompact hf (hKc j)

theorem sliceConstant_ne_top (K : ℝ≥0) :
    alpha (n - m) * alpha m / alpha n * (K : ℝ≥0∞) ^ m ≠ ⊤ := by
  have h1 : alpha (n - m) * alpha m / alpha n ≠ ∞ :=
    (ENNReal.div_lt_top (ENNReal.mul_ne_top (alpha_lt_top _).ne (alpha_lt_top _).ne)
      (alpha_pos n).ne').ne
  exact ENNReal.mul_ne_top h1 (ENNReal.pow_ne_top ENNReal.coe_ne_top)

/-- By (⋆), the slices of an `ℒⁿ`-null set are `H^{n-m}`-null for `ℒᵐ`-a.e. `y`. -/
theorem ae_slice_eq_zero_of_volume_eq_zero (hmn : m ≤ n) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (N ∩ f ⁻¹' {y}) = 0 := by
  obtain ⟨G, hGm, hGle, hGint⟩ := exists_measurable_slice_bound hmn hf N
  rw [hN, mul_zero, nonpos_iff_eq_zero] at hGint
  filter_upwards [(lintegral_eq_zero_iff hGm).1 hGint] with y hy
  exact nonpos_iff_eq_zero.1 ((hGle y).trans hy.le)

/-- By (⋆), the slices of a set of finite `ℒⁿ`-measure have finite `H^{n-m}`-measure for
`ℒᵐ`-a.e. `y`. -/
theorem ae_slice_ne_top_of_volume_ne_top (hmn : m ≤ n) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : volume V ≠ ⊤) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (V ∩ f ⁻¹' {y}) ≠ ⊤ := by
  obtain ⟨G, hGm, hGle, hGint⟩ := exists_measurable_slice_bound hmn hf V
  have hfin : ∫⁻ y, G y ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (sliceConstant_ne_top K) hV) hGint
  filter_upwards [ae_lt_top hGm hfin] with y hy
  exact ne_top_of_le_ne_top hy.ne (hGle y)

theorem exists_sliceRadius_le {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ k : ℕ, sliceRadius k ≤ ε := by
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε
  exact ⟨k, ENNReal.inv_le_inv.2 le_self_add |>.trans hk.le⟩

/-- **Case 3 of Lemma 3.5**: for `W` measurable of finite measure, the slice measure is
`ℒᵐ`-a.e. equal to a Borel function. -/
theorem aemeasurable_slice_of_measurableSet_of_finite (hmn : m ≤ n) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : MeasurableSet W) (hWfin : volume W ≠ ⊤) :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (W ∩ f ⁻¹' {y})) volume := by
  have hε : ∀ j : ℕ, ∃ U, W ⊆ U ∧ IsOpen U ∧ volume U < ⊤ ∧ volume (U \ W) < sliceRadius j :=
    fun j => hW.exists_isOpen_sdiff_lt hWfin (sliceRadius_ne_zero j)
  choose U hWU hUo hUfin hUW using hε
  set V : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => ⋂ i ∈ Iic j, U i with hV_def
  have hVo : ∀ j, IsOpen (V j) := fun j => (finite_Iic j).isOpen_biInter fun i _ => hUo i
  have hWV : ∀ j, W ⊆ V j := fun j => subset_iInter₂ fun i _ => hWU i
  have hVU : ∀ j, V j ⊆ U j := fun j => iInter₂_subset j (mem_Iic.2 le_rfl)
  have hVanti : Antitone V := fun i j hij =>
    biInter_mono (Iic_subset_Iic.2 hij) fun _ _ => subset_rfl
  set W' : Set (EuclideanSpace ℝ (Fin n)) := ⋂ j, V j with hW'_def
  have hWW' : W ⊆ W' := subset_iInter hWV
  have hnull : volume (W' \ W) = 0 := by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    obtain ⟨j, hj⟩ := exists_sliceRadius_le (ε := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
    calc volume (W' \ W) ≤ volume (U j \ W) :=
          measure_mono (sdiff_subset_sdiff_left ((iInter_subset _ j).trans (hVU j)))
      _ ≤ sliceRadius j := (hUW j).le
      _ ≤ 0 + ε := by simpa using hj
  have hV0fin : volume (V 0) ≠ ⊤ :=
    ne_top_of_le_ne_top (hUfin 0).ne (measure_mono (hVU 0))
  have hae1 := ae_slice_eq_zero_of_volume_eq_zero hmn hf hnull
  have hae2 := ae_slice_ne_top_of_volume_ne_top hmn hf hV0fin
  have hsing : ∀ y, MeasurableSet (f ⁻¹' {y}) := fun y =>
    hf.continuous.measurable (measurableSet_singleton y)
  have key : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ⨅ j, (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (V j ∩ f ⁻¹' {y}) =
        (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (W ∩ f ⁻¹' {y}) := by
    filter_upwards [hae1, hae2] with y h1 h2
    have e1 : W ∩ f ⁻¹' {y} = (W' ∩ f ⁻¹' {y}) \ ((W' \ W) ∩ f ⁻¹' {y}) := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩
        exact ⟨⟨hWW' hx, hy⟩, fun h => h.1.2 hx⟩
      · rintro ⟨⟨hx', hy⟩, hn⟩
        exact ⟨by_contra fun hx => hn ⟨⟨hx', hx⟩, hy⟩, hy⟩
    have e2 : W' ∩ f ⁻¹' {y} = ⋂ j, V j ∩ f ⁻¹' {y} := by rw [hW'_def, iInter_inter]
    rw [e1, measure_sdiff_null h1, e2]
    exact (Antitone.measure_iInter (fun i j hij => inter_subset_inter_left _ (hVanti hij))
      (fun j => ((hVo j).measurableSet.inter (hsing y)).nullMeasurableSet)
      ⟨0, h2⟩).symm
  exact (Measurable.iInf fun j =>
    measurable_slice_of_isOpen hf.continuous (hVo j)).aemeasurable.congr key

/-- **Case 4 of Lemma 3.5**: for `W` measurable, the slice measure is `ℒᵐ`-a.e. equal to a Borel
function. -/
theorem aemeasurable_slice_of_measurableSet (hmn : m ≤ n) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : MeasurableSet W) :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (W ∩ f ⁻¹' {y})) volume := by
  have hWk : ∀ k : ℕ, AEMeasurable (fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n)))
        ((W ∩ closedBall 0 k) ∩ f ⁻¹' {y})) volume := fun k =>
    aemeasurable_slice_of_measurableSet_of_finite hmn hf (hW.inter measurableSet_closedBall)
      (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right))
  have h : (fun y : EuclideanSpace ℝ (Fin m) =>
      (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n))) (W ∩ f ⁻¹' {y})) =
      fun y => ⨆ k : ℕ, (μHE[n - m] : Measure (EuclideanSpace ℝ (Fin n)))
        ((W ∩ closedBall 0 k) ∩ f ⁻¹' {y}) := by
    funext y
    have hs : W ∩ f ⁻¹' {y} = ⋃ k : ℕ, (W ∩ closedBall 0 k) ∩ f ⁻¹' {y} := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        exact ⟨N, ⟨hx, hN⟩, hy⟩
      · rintro ⟨N, ⟨hx, _⟩, hy⟩
        exact ⟨hx, hy⟩
    rw [hs]
    exact Monotone.measure_iUnion fun i j hij => inter_subset_inter_left _
      (inter_subset_inter_right _ (closedBall_subset_closedBall (by exact_mod_cast hij)))
  rw [h]
  exact AEMeasurable.iSup hWk

end AnalysisBase.GeometricMeasure
