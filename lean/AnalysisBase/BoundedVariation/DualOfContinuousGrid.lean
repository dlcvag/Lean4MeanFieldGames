/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/

import Mathlib
import AnalysisBase.FunctionalAnalysis.SignedRiesz

/-!
# Distribution functions and grid partitions for the dual of `C[0, 1]`

Helper results for `AnalysisBase.BoundedVariation.DualOfContinuous`, split off from it: the
distribution function `t ↦ ν([0, t])` of a signed measure on `[0, 1]`, the partition of `[0, 1]`
into cells of a monotone grid, and the signed-measure increments over those cells. They live in the
nested namespace `AnalysisBase.BoundedVariation.DualOfContinuous`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric AnalysisBase.FunctionalAnalysis
open scoped ENNReal BigOperators

namespace AnalysisBase.BoundedVariation.DualOfContinuous

noncomputable section

/-- The closed unit interval `[0, 1]` as a subset of `ℝ`, carrying the measurable space of signed
measures. -/
abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

/-! ### Distribution function of a signed measure on `[0, 1]` -/

/-- The distribution function `t ↦ ν([0, t])` of a signed measure `ν` on `[0, 1]`, extended by `0`
below `0` and by `ν([0, 1])` above `1`. -/
def cdfOfSignedMeasure (ν : SignedMeasure I01) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then ν (Subtype.val ⁻¹' Set.Icc 0 t)
  else ν Set.univ

/-- The distribution function of a signed measure on `[0, 1]` vanishes on `(-∞, 0]`. -/
lemma cdfOfSignedMeasure_le_zero (ν : SignedMeasure I01) {t : ℝ} (ht : t ≤ 0) :
    cdfOfSignedMeasure ν t = 0 := by
  simp [cdfOfSignedMeasure, ht]

/-- The distribution function of a signed measure on `[0, 1]` is constant on `[1, ∞)`. -/
lemma cdfOfSignedMeasure_ge_one (ν : SignedMeasure I01) {t : ℝ} (ht : 1 ≤ t) :
    cdfOfSignedMeasure ν t = cdfOfSignedMeasure ν 1 := by
  have h1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
  have ht0 : ¬ t ≤ 0 := by linarith
  have hpre : (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 1 = Set.univ := by
    ext ⟨x, hx⟩; exact ⟨fun _ => trivial, fun _ => hx⟩
  by_cases ht1 : t ≤ 1
  · have heq : t = 1 := le_antisymm ht1 ht
    rw [heq]
  · simp [cdfOfSignedMeasure, h1, ht0, ht1, hpre]

/-- The absolute value of a signed measure on a measurable set is bounded by its total variation
measure of that set. -/
lemma abs_signedMeasure_le_totalVariation (ν : SignedMeasure I01)
    {s : Set I01} (hs : MeasurableSet s) :
    |ν s| ≤ ν.totalVariation.real s := by
  have hdecomp : ν = ν.toJordanDecomposition.posPart.toSignedMeasure -
      ν.toJordanDecomposition.negPart.toSignedMeasure :=
    ν.toSignedMeasure_toJordanDecomposition.symm
  have hval : ν s = ν.toJordanDecomposition.posPart.real s -
      ν.toJordanDecomposition.negPart.real s := by
    conv_lhs => rw [hdecomp]
    simp [Measure.toSignedMeasure_apply_measurable hs, Measure.real]
  have htot : ν.totalVariation.real s = ν.toJordanDecomposition.posPart.real s +
      ν.toJordanDecomposition.negPart.real s := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
  rw [hval, htot, abs_le]
  have hp : 0 ≤ ν.toJordanDecomposition.posPart.real s := measureReal_nonneg
  have hn : 0 ≤ ν.toJordanDecomposition.negPart.real s := measureReal_nonneg
  exact ⟨by linarith, by linarith⟩

/-- Disjoint measurable partition of `I01` associated to a monotone grid `t : Fin (N + 1) → ℝ`
with values in `[0, 1]`. -/
def gridCell {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) : Set I01 :=
  if t i.castSucc = 0 ∧ 0 < t i.succ then
    Subtype.val ⁻¹' Set.Icc 0 (t i.succ)
  else if 0 < t i.castSucc then
    Subtype.val ⁻¹' Set.Ioc (t i.castSucc) (t i.succ)
  else
    ∅

/-- Each cell of the grid partition of `[0, 1]` is measurable. -/
lemma measurableSet_gridCell {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) :
    MeasurableSet (gridCell t i) := by
  unfold gridCell
  split_ifs
  · exact measurableSet_Icc.preimage measurable_subtype_coe
  · exact measurableSet_Ioc.preimage measurable_subtype_coe
  · exact MeasurableSet.empty

/-- A signed measure of a grid cell equals the increment of its distribution function across the
cell, for a monotone grid in `[0, 1]`. -/
lemma signedMeasure_gridCell {N : ℕ} (ν : SignedMeasure I01)
    {t : Fin (N + 1) → ℝ} (ht_mono : Monotone t) (ht_mem : ∀ k, t k ∈ I01) (i : Fin N) :
    ν (gridCell t i) = cdfOfSignedMeasure ν (t i.succ) - cdfOfSignedMeasure ν (t i.castSucc) := by
  have hle : t i.castSucc ≤ t i.succ := ht_mono (Fin.castSucc_le_succ i)
  have ha0 : 0 ≤ t i.castSucc := (ht_mem i.castSucc).1
  have ha1 : t i.castSucc ≤ 1 := (ht_mem i.castSucc).2
  have hb1 : t i.succ ≤ 1 := (ht_mem i.succ).2
  unfold gridCell
  by_cases ha_eq : t i.castSucc = 0
  · by_cases hb_pos : 0 < t i.succ
    · simp only [ha_eq, hb_pos, and_self, ↓reduceIte]
      have hnb0 : ¬ t i.succ ≤ 0 := not_le.mpr hb_pos
      simp [cdfOfSignedMeasure, hnb0, hb1]
    · have hb_eq : t i.succ = 0 := le_antisymm (not_lt.mp hb_pos) (ha_eq ▸ hle)
      simp [ha_eq, hb_eq, cdfOfSignedMeasure]
  · have ha_pos : 0 < t i.castSucc := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
    have hb_pos : 0 < t i.succ := lt_of_lt_of_le ha_pos hle
    simp only [ha_eq, false_and, ↓reduceIte, ha_pos]
    have hna0 : ¬ t i.castSucc ≤ 0 := not_le.mpr ha_pos
    have hnb0 : ¬ t i.succ ≤ 0 := not_le.mpr hb_pos
    simp only [cdfOfSignedMeasure, hna0, hnb0, ha1, hb1, ↓reduceIte]
    have hdisj : Disjoint ((Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 (t i.castSucc))
        ((Subtype.val : I01 → ℝ) ⁻¹' Set.Ioc (t i.castSucc) (t i.succ)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt.mpr hx1.2 hx2.1
    have hunion : (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 (t i.castSucc) ∪
        (Subtype.val : I01 → ℝ) ⁻¹' Set.Ioc (t i.castSucc) (t i.succ) =
        (Subtype.val : I01 → ℝ) ⁻¹' Set.Icc 0 (t i.succ) := by
      ext ⟨x, _⟩
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hle⟩
        · exact ⟨ha0.trans h1.le, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x ≤ t i.castSucc
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨not_le.mp hx, h2⟩
    have hadd := ν.of_union hdisj (measurableSet_Icc.preimage measurable_subtype_coe)
      (measurableSet_Ioc.preimage measurable_subtype_coe)
    rw [hunion] at hadd
    linarith

/-- The cells of the grid partition of `[0, 1]` associated to a monotone grid are pairwise disjoint.
-/
lemma pairwiseDisjoint_gridCell {N : ℕ}
    {t : Fin (N + 1) → ℝ} (ht_mono : Monotone t) :
    Pairwise (fun i j : Fin N => Disjoint (gridCell t i) (gridCell t j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hstep : t i.succ ≤ t j.castSucc := ht_mono (Fin.succ_le_castSucc_iff.mpr hlt)
  rw [Set.disjoint_left]
  intro x hxi hxj
  unfold gridCell at hxi hxj
  split_ifs at hxi with hi1 hi2 <;> split_ifs at hxj with hj1 hj2
  · linarith [hi1.2, hj1.1]
  · exact not_lt.mpr (hxi.2.trans hstep) hxj.1
  · exact hxj
  · linarith [hi2, ht_mono (Fin.castSucc_le_succ i), hstep, hj1.1]
  · exact not_lt.mpr (hxi.2.trans hstep) hxj.1
  · exact hxj
  · exact hxi
  · exact hxi
  · exact hxi

/-- A point of a grid cell lies between the two endpoints of that cell. -/
lemma gridCell_mem_bounds {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N} {x : I01}
    (hx : x ∈ gridCell t i) :
    t i.castSucc ≤ (x : ℝ) ∧ (x : ℝ) ≤ t i.succ := by
  unfold gridCell at hx
  split_ifs at hx with h1 h2
  · rw [h1.1]; exact hx
  · exact ⟨hx.1.le, hx.2⟩
  · exact hx.elim

/-- The cells of a grid from `0` to `1` cover `[0, 1]`. -/
lemma exists_mem_gridCell {N : ℕ} (_hN : 0 < N)
    {t : Fin (N + 1) → ℝ} (ht_mono : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last N) = 1)
    (x : I01) : ∃ i : Fin N, x ∈ gridCell t i := by
  by_cases hx0 : (x : ℝ) = 0
  · -- Find the smallest index k with 0 < t k
    classical
    let S : Finset (Fin (N + 1)) := Finset.univ.filter fun k : Fin (N + 1) => 0 < t k
    have hS : S.Nonempty :=
      ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht1]; norm_num⟩⟩
    let k := S.min' hS
    have hk_pos : 0 < t k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hk_ne0 : k ≠ 0 := fun h => by rw [h, ht0] at hk_pos; exact lt_irrefl 0 hk_pos
    have hk_val_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk_ne0 (Fin.ext h))
    let i : Fin N := ⟨k.1 - 1, by omega⟩
    have hi_succ : i.succ = k := Fin.ext (by simp [i]; omega)
    have hi_cast_lt : i.castSucc < k := by rw [← hi_succ]; exact Fin.castSucc_lt_succ
    have hi_cast_le0 : t i.castSucc ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hmem : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      exact not_lt.mpr (Finset.min'_le S _ hmem) hi_cast_lt
    have hi_cast_eq0 : t i.castSucc = 0 :=
      le_antisymm hi_cast_le0 (ht0 ▸ ht_mono (Fin.zero_le _))
    refine ⟨i, ?_⟩
    unfold gridCell
    rw [hi_succ]
    simp only [hi_cast_eq0, hk_pos, and_self, ↓reduceIte, Set.mem_preimage, Set.mem_Icc, hx0]
    exact ⟨le_rfl, hk_pos.le⟩
  · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
    classical
    let S : Finset (Fin (N + 1)) := Finset.univ.filter fun k : Fin (N + 1) => (x : ℝ) ≤ t k
    have hS : S.Nonempty :=
      ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht1]; exact x.2.2⟩⟩
    let k := S.min' hS
    have hk_ge : (x : ℝ) ≤ t k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hk_ne0 : k ≠ 0 := fun h => by rw [h, ht0] at hk_ge; linarith
    have hk_val_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk_ne0 (Fin.ext h))
    let i : Fin N := ⟨k.1 - 1, by omega⟩
    have hi_succ : i.succ = k := Fin.ext (by simp [i]; omega)
    have hi_cast_lt : i.castSucc < k := by rw [← hi_succ]; exact Fin.castSucc_lt_succ
    have hi_cast_lt_x : t i.castSucc < (x : ℝ) := by
      by_contra hge
      push Not at hge
      have hmem : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      exact not_lt.mpr (Finset.min'_le S _ hmem) hi_cast_lt
    refine ⟨i, ?_⟩
    unfold gridCell
    rw [hi_succ]
    by_cases h0 : t i.castSucc = 0
    · have hk_pos : 0 < t k := lt_of_lt_of_le hx_pos hk_ge
      simp only [h0, hk_pos, and_self, ↓reduceIte, Set.mem_preimage, Set.mem_Icc]
      exact ⟨x.2.1, hk_ge⟩
    · have ha_pos : 0 < t i.castSucc :=
        lt_of_le_of_ne (ht0 ▸ ht_mono (Fin.zero_le _)) (Ne.symm h0)
      simp only [h0, false_and, ↓reduceIte, ha_pos, Set.mem_preimage, Set.mem_Ioc]
      exact ⟨hi_cast_lt_x, hk_ge⟩

end
end AnalysisBase.BoundedVariation.DualOfContinuous
