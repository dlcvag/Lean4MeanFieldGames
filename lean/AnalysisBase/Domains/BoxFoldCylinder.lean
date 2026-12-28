/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxFold

/-!
# The `3^N` reflection cells over a time factor

`BoxFold.lean` decomposes the expanded box `U` into the `3^N` cells `Φₛ(Ω)`. The space-time
integrals of the recovery lemma are over `I × U` for a time set `I`; this file carries the
decomposition over a time factor `μ` (a σ-finite measure on `ℝ`, in practice Lebesgue measure on an
interval).

* `prod_restrict_expandedBox_eq_sum`: `μ ⊗ vol|_U = ∑ₛ (μ ⊗ boxMeasure).map (id × Φₛ)`.
* `integrable_prod_expandedBox_iff`, `integral_prod_expandedBox_eq_sum`: the change of variables
  `∫_{I × U} F = ∑ₛ ∫_{I × Ω} F(t, Φₛ y)`.
* `map_prodMap_boxFold`: `id × fold` pushes `μ ⊗ vol|_U` to `3^N` copies of `μ ⊗ boxMeasure`;
  hence `integral_prod_expandedBox_comp_boxFold` (`∫_{I × U} g ∘ (id × fold) = 3^N ∫_{I × Ω} g`) and
  `memLp_prod_expandedBox_comp_boxFold` (the `L^p` norms).
-/

open MeasureTheory Set Filter

namespace AnalysisBase.Domains

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

theorem measurableEmbedding_prodMap_boxCellMap (s : Fin N → SignType) :
    MeasurableEmbedding (Prod.map (id : ℝ → ℝ) (boxCellMap a b s)) :=
  MeasurableEmbedding.id.prodMap (measurableEmbedding_boxCellMap s)

/-- **The time factor times the expanded box is the sum of the `3^N` transported cylinders.** -/
theorem prod_restrict_expandedBox_eq_sum (hab : a ≤ b) (μ : Measure ℝ) [SFinite μ] :
    μ.prod (volume.restrict (expandedBox a b)) =
      ∑ s : Fin N → SignType,
        (μ.prod (boxMeasure a b)).map (Prod.map (id : ℝ → ℝ) (boxCellMap a b s)) := by
  rw [restrict_expandedBox_eq_sum hab, ← Measure.sum_fintype, Measure.prod_sum_right,
    Measure.sum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := Measure.map_prod_map μ (boxMeasure a b) (f := (id : ℝ → ℝ)) (g := boxCellMap a b s)
    measurable_id (measurable_boxCellMap s)
  rw [Measure.map_id] at this
  exact this

/-- A function is integrable over `μ ⊗ vol|_U` iff its composition with each of the `3^N`
reflections is integrable over `μ ⊗ boxMeasure`. -/
theorem integrable_prod_expandedBox_iff (hab : a ≤ b) (μ : Measure ℝ) [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] {F : ℝ × (Fin N → ℝ) → E} :
    Integrable F (μ.prod (volume.restrict (expandedBox a b))) ↔
      ∀ s, Integrable (fun z : ℝ × (Fin N → ℝ) => F (z.1, boxCellMap a b s z.2))
        (μ.prod (boxMeasure a b)) := by
  rw [prod_restrict_expandedBox_eq_sum hab μ, integrable_finsetSum_measure]
  exact forall_congr' fun s => by
    simp only [Finset.mem_univ, true_implies]
    exact (measurableEmbedding_prodMap_boxCellMap (a := a) (b := b) s).integrable_map_iff

/-- **Change of variables over the `3^N` cells, with a time factor.** -/
theorem integral_prod_expandedBox_eq_sum (hab : a ≤ b) (μ : Measure ℝ) [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × (Fin N → ℝ) → E}
    (hF : Integrable F (μ.prod (volume.restrict (expandedBox a b)))) :
    ∫ z, F z ∂(μ.prod (volume.restrict (expandedBox a b))) =
      ∑ s : Fin N → SignType, ∫ z, F (z.1, boxCellMap a b s z.2) ∂(μ.prod (boxMeasure a b)) := by
  have hF' := hF
  rw [prod_restrict_expandedBox_eq_sum hab μ] at hF'
  rw [prod_restrict_expandedBox_eq_sum hab μ, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun s _ =>
      (measurableEmbedding_prodMap_boxCellMap (a := a) (b := b) s).integral_map F
  · exact fun s _ => hF'.mono_measure (Finset.single_le_sum (f := fun s =>
      (μ.prod (boxMeasure a b)).map (Prod.map (id : ℝ → ℝ) (boxCellMap a b s)))
      (fun _ _ => Measure.zero_le _) (Finset.mem_univ s))

/-- Almost every point of `μ ⊗ boxMeasure` has its space coordinate in the open box. -/
theorem ae_prod_snd_mem_boxOpen (μ : Measure ℝ) [SFinite μ] :
    ∀ᵐ z ∂(μ.prod (boxMeasure a b)), z.2 ∈ boxOpen a b := by
  have hm : MeasurableSet {z : ℝ × (Fin N → ℝ) | z.2 ∉ boxOpen a b} :=
    (measurableSet_boxOpen a b).compl.preimage measurable_snd
  rw [ae_iff, Measure.measure_prod_null (by simpa using hm)]
  filter_upwards with x
  show (volume.restrict (boxOpen a b)) (boxOpen a b)ᶜ = 0
  rw [Measure.restrict_apply (measurableSet_boxOpen a b).compl]
  simp

/-- **The map `id × fold` pushes the time factor times the expanded box to `3^N` copies of the
time factor times the box.** -/
theorem map_prodMap_boxFold (hab : a ≤ b) (μ : Measure ℝ) [SFinite μ] :
    (μ.prod (volume.restrict (expandedBox a b))).map (Prod.map (id : ℝ → ℝ) (boxFold a b)) =
      ((3 : ENNReal) ^ N) • μ.prod (boxMeasure a b) := by
  have hmeas : Measurable (Prod.map (id : ℝ → ℝ) (boxFold a b)) :=
    measurable_id.prodMap (measurable_boxFold hab)
  ext t ht
  rw [Measure.map_apply hmeas ht, prod_restrict_expandedBox_eq_sum hab μ, Measure.coe_finsetSum,
    Finset.sum_apply]
  have h1 : ∀ s : Fin N → SignType,
      ((μ.prod (boxMeasure a b)).map (Prod.map (id : ℝ → ℝ) (boxCellMap a b s)))
        (Prod.map (id : ℝ → ℝ) (boxFold a b) ⁻¹' t) = (μ.prod (boxMeasure a b)) t := fun s => by
    rw [Measure.map_apply (measurable_id.prodMap (measurable_boxCellMap s)) (hmeas ht)]
    refine measure_congr ?_
    filter_upwards [ae_prod_snd_mem_boxOpen (a := a) (b := b) μ] with z hz
    have := boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hz)
    exact propext (by simp [Prod.map, this])
  simp only [h1, Finset.sum_const, Finset.card_univ, card_signPatterns, Measure.smul_apply,
    nsmul_eq_mul, smul_eq_mul]
  norm_num

/-- **`∫_{I × U} g ∘ (id × fold) = 3^N ∫_{I × Ω} g`.** -/
theorem integral_prod_expandedBox_comp_boxFold (hab : a ≤ b) (μ : Measure ℝ) [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ × (Fin N → ℝ) → E) :
    ∫ z, g (z.1, boxFold a b z.2) ∂(μ.prod (volume.restrict (expandedBox a b))) =
      (3 : ℝ) ^ N • ∫ z, g z ∂(μ.prod (boxMeasure a b)) := by
  have hmeas : Measurable (Prod.map (id : ℝ → ℝ) (boxFold a b)) :=
    measurable_id.prodMap (measurable_boxFold hab)
  by_cases hg : Integrable g (μ.prod (boxMeasure a b))
  · have hI : Integrable (fun z : ℝ × (Fin N → ℝ) => g (z.1, boxFold a b z.2))
        (μ.prod (volume.restrict (expandedBox a b))) := by
      have h : Integrable g ((μ.prod (volume.restrict (expandedBox a b))).map
          (Prod.map (id : ℝ → ℝ) (boxFold a b))) := by
        rw [map_prodMap_boxFold hab μ]
        exact hg.smul_measure (ENNReal.pow_ne_top (by simp))
      have hm : AEStronglyMeasurable g ((μ.prod (volume.restrict (expandedBox a b))).map
          (Prod.map (id : ℝ → ℝ) (boxFold a b))) := by
        rw [map_prodMap_boxFold hab μ]
        exact hg.aestronglyMeasurable.smul_measure _
      exact (integrable_map_measure hm (hmeas.aemeasurable)).1 h
    rw [integral_prod_expandedBox_eq_sum hab μ hI]
    have : ∀ s : Fin N → SignType,
        ∫ z, g (z.1, boxFold a b (boxCellMap a b s z.2)) ∂(μ.prod (boxMeasure a b)) =
          ∫ z, g z ∂(μ.prod (boxMeasure a b)) := fun s => by
      refine integral_congr_ae ?_
      filter_upwards [ae_prod_snd_mem_boxOpen (a := a) (b := b) μ] with z hz
      rw [boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hz)]
    simp only [this, Finset.sum_const, Finset.card_univ, card_signPatterns]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  · have h2 : ¬ Integrable (fun z : ℝ × (Fin N → ℝ) => g (z.1, boxFold a b z.2))
        (μ.prod (volume.restrict (expandedBox a b))) := fun h => hg (by
      rw [integrable_prod_expandedBox_iff hab μ] at h
      refine (h 0).congr ?_
      filter_upwards [ae_prod_snd_mem_boxOpen (a := a) (b := b) μ] with z hz
      rw [boxCellMap_zero, id, boxFold_of_mem_Icc (boxOpen_subset_Icc a b hz)])
    rw [integral_undef hg, integral_undef h2, smul_zero]

/-- **`L^p` membership under the fold, with a time factor.** -/
theorem memLp_prod_expandedBox_comp_boxFold (hab : a ≤ b) (μ : Measure ℝ) [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] {g : ℝ × (Fin N → ℝ) → E} {p : ENNReal}
    (hg : MemLp g p (μ.prod (boxMeasure a b))) :
    MemLp (fun z : ℝ × (Fin N → ℝ) => g (z.1, boxFold a b z.2)) p
      (μ.prod (volume.restrict (expandedBox a b))) := by
  have hg' : MemLp g p ((μ.prod (volume.restrict (expandedBox a b))).map
      (Prod.map (id : ℝ → ℝ) (boxFold a b))) := by
    rw [map_prodMap_boxFold hab μ]
    exact hg.smul_measure (ENNReal.pow_ne_top (by simp))
  exact (memLp_map_measure_iff hg'.aestronglyMeasurable
    (measurable_id.prodMap (measurable_boxFold hab)).aemeasurable).1 hg'

end

end AnalysisBase.Domains
