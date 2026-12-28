/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.BoxMeasure

/-!
# The box fold and its `3^N` reflection cells

For the box `Ω = ∏ᵢ (aᵢ, bᵢ)` in `Fin N → ℝ` the *expanded box* `U = ∏ᵢ (2aᵢ - bᵢ, 2bᵢ - aᵢ)`
contains three copies of `Ω` in each coordinate. It is the union, up to a null set (the
interfaces), of `3^N` open cells `boxCell a b s`, indexed by a sign pattern `s : Fin N → SignType`:
`sᵢ = 0` is the middle interval `(aᵢ, bᵢ)`, `sᵢ = -1` the left copy `(2aᵢ - bᵢ, aᵢ)` and `sᵢ = 1`
the right copy `(bᵢ, 2bᵢ - aᵢ)`.

* `fold1D a b`, `boxFold a b`: the coordinatewise fold onto `[a, b]`, continuous, piecewise affine
  with slope `±1`, hence `1`-Lipschitz (`lipschitzWith_one_boxFold`), and the identity on the
  closed box.
* `boxCellMap a b s`: the coordinatewise reflection `Ω → boxCell a b s`, an affine isometry with
  Jacobian `±1` (an involution, `boxCellMap_involutive`), measure preserving
  (`boxCellMap_measurePreserving`), the identity for `s = 0`. On the cell it is the fold
  (`boxFold_eq_boxCellMap`), and `boxFold ∘ boxCellMap s = id` on the closed box.
* `boxCell_pairwiseDisjoint`, `expandedBox_ae_eq_iUnion_boxCell`: the cells are disjoint and cover
  the expanded box up to a null set. The paper's `lem:regularization2` partitions `U` in this way.
* `restrict_expandedBox_eq_sum`: `volume|_U = ∑ₛ (boxMeasure).map (boxCellMap s)`, and from it
  `integral_expandedBox_eq_sum`, `integral_expandedBox_comp_boxFold`: the change of variables
  `∫_U g ∘ boxFold = 3^N ∫_Ω g`.
-/

open MeasureTheory Set Filter

namespace AnalysisBase.Domains

noncomputable section

/-- One-dimensional fold of `ℝ` onto `[a, b]`: reflection in `a` below `a`, the identity on
`[a, b]`, reflection in `b` above `b`. Continuous and piecewise affine with slope `±1`. -/
def fold1D (a b x : ℝ) : ℝ := if x < a then 2 * a - x else if x ≤ b then x else 2 * b - x

/-- The slope of `fold1D a b`: `-1` outside `[a, b]` and `1` inside. -/
def foldSign1D (a b x : ℝ) : ℝ := if x < a ∨ b < x then -1 else 1

/-- The one-dimensional reflection of `[a, b]` onto the cell of sign `s`: the identity for `0`,
reflection in `a` for `-1`, reflection in `b` for `1`. -/
def cellMap1D (a b : ℝ) : SignType → ℝ → ℝ
  | SignType.zero => fun y => y
  | SignType.neg => fun y => 2 * a - y
  | SignType.pos => fun y => 2 * b - y

/-- The slope of `cellMap1D`: `1` for sign `0`, `-1` otherwise. -/
def cellSign1D : SignType → ℝ
  | SignType.zero => 1
  | SignType.neg => -1
  | SignType.pos => -1

/-- The one-dimensional cell of sign `s`: `(a, b)`, `(2a - b, a)` or `(b, 2b - a)`. -/
def cellInterval (a b : ℝ) : SignType → Set ℝ
  | SignType.zero => Ioo a b
  | SignType.neg => Ioo (2 * a - b) a
  | SignType.pos => Ioo b (2 * b - a)

variable {N : ℕ} (a b : Fin N → ℝ)

/-- The coordinatewise fold `ℝ^N → [a, b]`. -/
def boxFold (x : Fin N → ℝ) : Fin N → ℝ := fun i => fold1D (a i) (b i) (x i)

/-- The coordinatewise slope of `boxFold`. -/
def boxFoldSign (x : Fin N → ℝ) : Fin N → ℝ := fun i => foldSign1D (a i) (b i) (x i)

/-- The expanded box `U = ∏ᵢ (2aᵢ - bᵢ, 2bᵢ - aᵢ)` of three copies of `Ω` in each coordinate. -/
def expandedBox : Set (Fin N → ℝ) := boxOpen (fun i => 2 * a i - b i) (fun i => 2 * b i - a i)

/-- The reflection `Ω → boxCell a b s`, coordinatewise `y ↦ y`, `2aᵢ - y` or `2bᵢ - y`. -/
def boxCellMap (s : Fin N → SignType) (y : Fin N → ℝ) : Fin N → ℝ :=
  fun i => cellMap1D (a i) (b i) (s i) (y i)

/-- The coordinatewise slope `±1` of `boxCellMap a b s`. -/
def boxCellSign (s : Fin N → SignType) : Fin N → ℝ := fun i => cellSign1D (s i)

/-- The open reflection cell of sign pattern `s`. -/
def boxCell (s : Fin N → SignType) : Set (Fin N → ℝ) :=
  Set.pi univ fun i => cellInterval (a i) (b i) (s i)

section OneD

variable {a b : ℝ}

/-! ### The one-dimensional pieces -/

theorem fold1D_of_lt {x : ℝ} (h : x < a) : fold1D a b x = 2 * a - x := by simp [fold1D, h]

theorem fold1D_of_mem_Icc {x : ℝ} (hx : x ∈ Icc a b) : fold1D a b x = x := by
  simp [fold1D, not_lt.2 hx.1, hx.2]

theorem fold1D_of_gt {x : ℝ} (hab : a ≤ b) (h : b < x) : fold1D a b x = 2 * b - x := by
  simp [fold1D, not_lt.2 (hab.trans h.le), not_le.2 h]

theorem foldSign1D_of_mem_Icc {x : ℝ} (hx : x ∈ Icc a b) : foldSign1D a b x = 1 := by
  simp [foldSign1D, not_lt.2 hx.1, not_lt.2 hx.2]

/-- The one-dimensional fold is `1`-Lipschitz. -/
theorem fold1D_sub_le (hab : a ≤ b) {x y : ℝ} (hxy : x ≤ y) :
    |fold1D a b x - fold1D a b y| ≤ y - x := by
  rw [abs_le]
  unfold fold1D
  split_ifs <;> constructor <;> linarith

theorem abs_fold1D_sub_le (hab : a ≤ b) (x y : ℝ) : |fold1D a b x - fold1D a b y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    simpa using fold1D_sub_le hab h
  · calc |fold1D a b x - fold1D a b y| = |fold1D a b y - fold1D a b x| := abs_sub_comm _ _
      _ ≤ x - y := fold1D_sub_le hab h
      _ = |x - y| := (abs_of_nonneg (sub_nonneg.2 h)).symm

theorem fold1D_mem_Icc (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc (2 * a - b) (2 * b - a)) :
    fold1D a b x ∈ Icc a b := by
  unfold fold1D
  split_ifs with h1 h2
  · exact ⟨by linarith, by linarith [hx.1]⟩
  · exact ⟨not_lt.1 h1, h2⟩
  · exact ⟨by linarith [hx.2], by linarith [not_le.1 h2]⟩

theorem cellMap1D_involutive (a b : ℝ) (s : SignType) :
    Function.Involutive (cellMap1D a b s) := by
  cases s <;> intro y <;> simp [cellMap1D]

theorem measurable_cellMap1D (a b : ℝ) (s : SignType) : Measurable (cellMap1D a b s) := by
  cases s <;> simp only [cellMap1D] <;> fun_prop

theorem measurePreserving_cellMap1D (a b : ℝ) (s : SignType) :
    MeasurePreserving (cellMap1D a b s) volume volume := by
  cases s
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_sub_left volume (2 * a)
  · exact Measure.measurePreserving_sub_left volume (2 * b)

theorem mem_cellInterval_iff (a b : ℝ) (s : SignType) (x : ℝ) :
    x ∈ cellInterval a b s ↔ cellMap1D a b s x ∈ Ioo a b := by
  cases s <;> simp only [cellInterval, cellMap1D, mem_Ioo] <;> constructor <;> intro h <;>
    constructor <;> linarith [h.1, h.2]

theorem cellMap1D_comp_fold1D_of_mem_Icc (hab : a ≤ b) (s : SignType) {y : ℝ} (hy : y ∈ Icc a b) :
    fold1D a b (cellMap1D a b s y) = y := by
  cases s
  · exact fold1D_of_mem_Icc hy
  · simp only [cellMap1D]
    rcases hy.1.eq_or_lt with h | h
    · subst h
      have : 2 * a - a = a := by ring
      rw [this]
      exact fold1D_of_mem_Icc ⟨le_rfl, hab⟩
    · rw [fold1D_of_lt (by linarith)]; ring
  · simp only [cellMap1D]
    rcases hy.2.eq_or_lt with h | h
    · subst h
      have : 2 * y - y = y := by ring
      rw [this]
      exact fold1D_of_mem_Icc ⟨hab, le_rfl⟩
    · rw [fold1D_of_gt hab (by linarith)]; ring

theorem fold1D_eq_cellMap1D (hab : a ≤ b) (s : SignType) {x : ℝ} (hx : x ∈ cellInterval a b s) :
    fold1D a b x = cellMap1D a b s x := by
  cases s
  · simp only [cellInterval, cellMap1D] at *
    exact fold1D_of_mem_Icc (Ioo_subset_Icc_self hx)
  · exact fold1D_of_lt hx.2
  · exact fold1D_of_gt hab hx.1

theorem foldSign1D_eq_cellSign1D (hab : a ≤ b) (s : SignType) {x : ℝ}
    (hx : x ∈ cellInterval a b s) : foldSign1D a b x = cellSign1D s := by
  cases s
  · simp only [cellInterval] at hx
    simp [foldSign1D, cellSign1D, not_lt.2 hx.1.le, not_lt.2 hx.2.le]
  · simp [foldSign1D, cellSign1D, hx.2]
  · simp [foldSign1D, cellSign1D, hx.1]

theorem cellInterval_disjoint (hab : a ≤ b) {s t : SignType} (h : s ≠ t) :
    Disjoint (cellInterval a b s) (cellInterval a b t) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  cases s <;> cases t <;> simp only [cellInterval, mem_Ioo] at hx hx' <;>
    first | exact h rfl | linarith [hx.1, hx.2, hx'.1, hx'.2]

theorem cellInterval_subset (hab : a ≤ b) (s : SignType) :
    cellInterval a b s ⊆ Ioo (2 * a - b) (2 * b - a) := by
  intro x hx
  cases s <;> simp only [cellInterval, mem_Ioo] at hx ⊢ <;> constructor <;> linarith [hx.1, hx.2]

theorem cellInterval_cover (hab : a ≤ b) {x : ℝ} (hx : x ∈ Ioo (2 * a - b) (2 * b - a))
    (ha : x ≠ a) (hb : x ≠ b) : ∃ s, x ∈ cellInterval a b s := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact ⟨SignType.neg, by simp only [cellInterval, mem_Ioo]; exact ⟨hx.1, h⟩⟩
  rcases lt_or_gt_of_ne hb with h' | h'
  · exact ⟨SignType.zero, by simp only [cellInterval, mem_Ioo]; exact ⟨h, h'⟩⟩
  · exact ⟨SignType.pos, by simp only [cellInterval, mem_Ioo]; exact ⟨h', hx.2⟩⟩

end OneD

variable {a b}

/-! ### The fold on `Fin N → ℝ` -/

theorem boxFold_apply (x : Fin N → ℝ) (i : Fin N) :
    boxFold a b x i = fold1D (a i) (b i) (x i) := rfl

/-- **The fold is `1`-Lipschitz**, for the supremum norm of `Fin N → ℝ`. -/
theorem lipschitzWith_one_boxFold (hab : a ≤ b) : LipschitzWith 1 (boxFold a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  rw [Real.dist_eq]
  exact (abs_fold1D_sub_le (hab i) (x i) (y i)).trans (dist_le_pi_dist x y i)

theorem continuous_boxFold (hab : a ≤ b) : Continuous (boxFold a b) :=
  (lipschitzWith_one_boxFold hab).continuous

theorem measurable_boxFold (hab : a ≤ b) : Measurable (boxFold a b) :=
  (continuous_boxFold hab).measurable

/-- The fold maps the closed expanded box into the closed box. -/
theorem mapsTo_boxFold (hab : a ≤ b) :
    MapsTo (boxFold a b) (Icc (fun i => 2 * a i - b i) fun i => 2 * b i - a i) (Icc a b) := by
  intro x hx
  rw [← pi_univ_Icc] at hx ⊢
  intro i _
  exact fold1D_mem_Icc (hab i) (hx i (mem_univ i))

/-- The fold is the identity on the closed box. -/
theorem boxFold_of_mem_Icc {x : Fin N → ℝ} (hx : x ∈ Icc a b) : boxFold a b x = x :=
  funext fun i => fold1D_of_mem_Icc ⟨hx.1 i, hx.2 i⟩

/-! ### The reflections -/

theorem boxCellMap_involutive (s : Fin N → SignType) : Function.Involutive (boxCellMap a b s) :=
  fun y => funext fun i => cellMap1D_involutive (a i) (b i) (s i) (y i)

/-- The central cell `s = 0` has the identity as its reflection. -/
theorem boxCellMap_zero : boxCellMap a b (0 : Fin N → SignType) = id := rfl

theorem measurable_boxCellMap (s : Fin N → SignType) : Measurable (boxCellMap a b s) :=
  measurable_pi_iff.2 fun i => (measurable_cellMap1D (a i) (b i) (s i)).comp
    (measurable_pi_apply i)

/-- **Each reflection is measure preserving** (an affine isometry with Jacobian `±1`). -/
theorem boxCellMap_measurePreserving (s : Fin N → SignType) :
    MeasurePreserving (boxCellMap a b s) volume volume :=
  MeasureTheory.volume_preserving_pi fun i => measurePreserving_cellMap1D (a i) (b i) (s i)

/-- Each reflection is a measurable equivalence of `Fin N → ℝ` (it is an involution). -/
def boxCellEquiv (s : Fin N → SignType) : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) where
  toEquiv := (boxCellMap_involutive (a := a) (b := b) s).toPerm
  measurable_toFun := measurable_boxCellMap s
  measurable_invFun := measurable_boxCellMap s

theorem measurableEmbedding_boxCellMap (s : Fin N → SignType) :
    MeasurableEmbedding (boxCellMap a b s) :=
  (boxCellEquiv (a := a) (b := b) s).measurableEmbedding

theorem boxCellMap_comp_boxFold (hab : a ≤ b) (s : Fin N → SignType) {y : Fin N → ℝ}
    (hy : y ∈ Icc a b) : boxFold a b (boxCellMap a b s y) = y :=
  funext fun i => cellMap1D_comp_fold1D_of_mem_Icc (hab i) (s i) ⟨hy.1 i, hy.2 i⟩

theorem mem_boxCell {s : Fin N → SignType} {x : Fin N → ℝ} :
    x ∈ boxCell a b s ↔ boxCellMap a b s x ∈ boxOpen a b := by
  rw [boxCell, boxOpen, mem_univ_pi, mem_univ_pi]
  exact forall_congr' fun i => mem_cellInterval_iff (a i) (b i) (s i) (x i)

theorem boxCell_eq_preimage (s : Fin N → SignType) :
    boxCell a b s = boxCellMap a b s ⁻¹' boxOpen a b := by
  ext x; exact mem_boxCell

theorem boxCellMap_preimage_boxCell (s : Fin N → SignType) :
    boxCellMap a b s ⁻¹' boxCell a b s = boxOpen a b := by
  rw [boxCell_eq_preimage, ← preimage_comp, (boxCellMap_involutive s).comp_self]; rfl

theorem measurableSet_boxCell (s : Fin N → SignType) : MeasurableSet (boxCell a b s) := by
  rw [boxCell_eq_preimage]
  exact measurableSet_boxOpen a b |>.preimage (measurable_boxCellMap s)

theorem boxCell_zero : boxCell a b (0 : Fin N → SignType) = boxOpen a b := rfl

/-- On the open cell, the fold is the reflection. -/
theorem boxFold_eq_boxCellMap (hab : a ≤ b) {s : Fin N → SignType} {x : Fin N → ℝ}
    (hx : x ∈ boxCell a b s) : boxFold a b x = boxCellMap a b s x :=
  funext fun i => fold1D_eq_cellMap1D (hab i) (s i) (mem_univ_pi.1 hx i)

/-- On the open cell, the slope of the fold is the slope of the reflection. -/
theorem boxFoldSign_eq_boxCellSign (hab : a ≤ b) {s : Fin N → SignType} {x : Fin N → ℝ}
    (hx : x ∈ boxCell a b s) : boxFoldSign a b x = boxCellSign s :=
  funext fun i => foldSign1D_eq_cellSign1D (hab i) (s i) (mem_univ_pi.1 hx i)

/-- The image of the open box under the reflection is the cell. -/
theorem image_boxCellMap_boxOpen (s : Fin N → SignType) :
    boxCellMap a b s '' boxOpen a b = boxCell a b s := by
  have h := congrFun (Set.image_eq_preimage_of_inverse (boxCellMap_involutive (a := a) (b := b) s)
    (boxCellMap_involutive s)) (boxOpen a b)
  rw [h, ← boxCell_eq_preimage]

/-! ### Cells: disjointness, cover, measure -/

theorem boxCell_disjoint (hab : a ≤ b) {s t : Fin N → SignType} (h : s ≠ t) :
    Disjoint (boxCell a b s) (boxCell a b t) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.1 (cellInterval_disjoint (hab i) hi)
    (mem_univ_pi.1 hx i) (mem_univ_pi.1 hy i)

/-- **The `3^N` open cells are pairwise disjoint.** -/
theorem boxCell_pairwiseDisjoint (hab : a ≤ b) :
    Pairwise (Function.onFun Disjoint (boxCell a b : (Fin N → SignType) → Set (Fin N → ℝ))) :=
  fun _ _ h => boxCell_disjoint hab h

theorem boxCell_subset_expandedBox (hab : a ≤ b) (s : Fin N → SignType) :
    boxCell a b s ⊆ expandedBox a b := fun x hx =>
  (mem_boxOpen _ _).2 fun i => cellInterval_subset (hab i) (s i) (mem_univ_pi.1 hx i)

/-- The interfaces: the points with some coordinate on a face `aᵢ` or `bᵢ` of the middle box. -/
def boxInterfaces (a b : Fin N → ℝ) : Set (Fin N → ℝ) := ⋃ i, {x | x i = a i} ∪ {x | x i = b i}

theorem volume_boxInterfaces : volume (boxInterfaces a b) = 0 := by
  refine measure_iUnion_null fun i => measure_union_null ?_ ?_ <;>
    · rw [volume_pi]; exact Measure.pi_hyperplane _ i _

/-- **The cells cover the expanded box up to a null set** (the interfaces). -/
theorem expandedBox_diff_subset (hab : a ≤ b) :
    expandedBox a b \ ⋃ s, boxCell a b s ⊆ boxInterfaces a b := by
  intro x ⟨hxU, hxc⟩
  by_contra hx
  simp only [boxInterfaces, mem_iUnion, mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hx
  have hc : ∀ i, ∃ t : SignType, x i ∈ cellInterval (a i) (b i) t := fun i =>
    cellInterval_cover (hab i) ((mem_boxOpen _ _).1 hxU i) (hx i).1 (hx i).2
  choose t ht using hc
  exact hxc (mem_iUnion.2 ⟨t, mem_univ_pi.2 ht⟩)

theorem expandedBox_ae_eq_iUnion_boxCell (hab : a ≤ b) :
    expandedBox a b =ᵐ[volume] ⋃ s, boxCell a b s := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (expandedBox_diff_subset hab) volume_boxInterfaces, ?_⟩
  rw [sdiff_eq_empty.2 (iUnion_subset fun s => boxCell_subset_expandedBox hab s)]
  simp

/-- **Reflection transports the box measure to the cell.** -/
theorem map_boxCellMap_boxMeasure (s : Fin N → SignType) :
    (boxMeasure a b).map (boxCellMap a b s) = volume.restrict (boxCell a b s) := by
  have h := Measure.restrict_map (μ := (volume : Measure (Fin N → ℝ)))
    (measurable_boxCellMap (a := a) (b := b) s) (measurableSet_boxCell (a := a) (b := b) s)
  rw [(boxCellMap_measurePreserving (a := a) (b := b) s).map_eq, boxCellMap_preimage_boxCell] at h
  exact h.symm

/-- **The expanded box measure is the sum of the transported box measures**: the `3^N` cells,
each carrying a copy of `Ω` through a measure-preserving reflection. -/
theorem restrict_expandedBox_eq_sum (hab : a ≤ b) :
    volume.restrict (expandedBox a b) =
      ∑ s : Fin N → SignType, (boxMeasure a b).map (boxCellMap a b s) := by
  rw [Measure.restrict_congr_set (expandedBox_ae_eq_iUnion_boxCell hab),
    Measure.restrict_iUnion (boxCell_pairwiseDisjoint hab) measurableSet_boxCell,
    Measure.sum_fintype]
  exact Finset.sum_congr rfl fun s _ => (map_boxCellMap_boxMeasure s).symm

/-- The expanded box has `3^N` cells. -/
theorem card_signPatterns : Fintype.card (Fin N → SignType) = 3 ^ N := by
  rw [Fintype.card_fun, Fintype.card_fin]; rfl

/-- The volume of the expanded box is `3^N` times that of the box. -/
theorem volume_expandedBox (hab : a ≤ b) :
    volume (expandedBox a b) = 3 ^ N * volume (boxOpen a b) := by
  have := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) (restrict_expandedBox_eq_sum hab)
  simp only [Measure.restrict_apply_univ, Measure.coe_finsetSum, Finset.sum_apply] at this
  rw [this]
  have h1 : ∀ s : Fin N → SignType,
      ((boxMeasure a b).map (boxCellMap a b s)) univ = volume (boxOpen a b) := fun s => by
    rw [Measure.map_apply (measurable_boxCellMap s) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  simp only [h1, Finset.sum_const, Finset.card_univ, card_signPatterns, nsmul_eq_mul]
  norm_num

/-! ### Change of variables -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function is integrable on the expanded box iff its composition with each of the `3^N`
reflections is integrable on the box. -/
theorem integrableOn_expandedBox_iff (hab : a ≤ b) {F : (Fin N → ℝ) → E} :
    IntegrableOn F (expandedBox a b) ↔
      ∀ s, Integrable (fun y => F (boxCellMap a b s y)) (boxMeasure a b) := by
  rw [IntegrableOn, restrict_expandedBox_eq_sum hab, integrable_finsetSum_measure]
  exact forall_congr' fun s => by
    simp only [Finset.mem_univ, true_implies]
    exact (measurableEmbedding_boxCellMap (a := a) (b := b) s).integrable_map_iff

/-- **Change of variables over the `3^N` cells**: for `F` integrable on the expanded box,
`∫_U F = ∑ₛ ∫_Ω F (Φₛ y) dy`. -/
theorem integral_expandedBox_eq_sum (hab : a ≤ b) {F : (Fin N → ℝ) → E}
    (hF : IntegrableOn F (expandedBox a b)) :
    ∫ x in expandedBox a b, F x = ∑ s, ∫ y, F (boxCellMap a b s y) ∂boxMeasure a b := by
  have hF' := hF
  rw [IntegrableOn, restrict_expandedBox_eq_sum hab] at hF'
  rw [restrict_expandedBox_eq_sum hab, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun s _ =>
      (measurableEmbedding_boxCellMap (a := a) (b := b) s).integral_map F
  · exact fun s _ => hF'.mono_measure (Finset.single_le_sum (f := fun s =>
      (boxMeasure a b).map (boxCellMap a b s)) (fun _ _ => Measure.zero_le _) (Finset.mem_univ s))

/-- A function that is integrable on the box composed with the fold is integrable on the
expanded box. -/
theorem integrableOn_expandedBox_comp_boxFold (hab : a ≤ b) {g : (Fin N → ℝ) → E}
    (hg : Integrable g (boxMeasure a b)) :
    IntegrableOn (fun x => g (boxFold a b x)) (expandedBox a b) := by
  rw [integrableOn_expandedBox_iff hab]
  intro s
  refine hg.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
  rw [boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)]

/-- **The change of variables `∫_U g ∘ fold = 3^N ∫_Ω g`.** -/
theorem integral_expandedBox_comp_boxFold (hab : a ≤ b) (g : (Fin N → ℝ) → E) :
    ∫ x in expandedBox a b, g (boxFold a b x) = (3 : ℝ) ^ N • ∫ y, g y ∂boxMeasure a b := by
  by_cases hg : Integrable g (boxMeasure a b)
  · rw [integral_expandedBox_eq_sum hab (integrableOn_expandedBox_comp_boxFold hab hg)]
    have : ∀ s : Fin N → SignType, ∫ y, g (boxFold a b (boxCellMap a b s y)) ∂boxMeasure a b =
        ∫ y, g y ∂boxMeasure a b := fun s => by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
      rw [boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)]
    simp only [this, Finset.sum_const, Finset.card_univ, card_signPatterns]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  · have h2 : ¬ IntegrableOn (fun x => g (boxFold a b x)) (expandedBox a b) := fun h => hg (by
      rw [integrableOn_expandedBox_iff hab] at h
      refine (h 0).congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
      rw [boxCellMap_zero, id, boxFold_of_mem_Icc (boxOpen_subset_Icc a b hy)])
    rw [integral_undef hg, integral_undef h2, smul_zero]

/-- **The fold pushes the expanded box measure to `3^N` copies of the box measure.** -/
theorem map_boxFold_restrict_expandedBox (hab : a ≤ b) :
    (volume.restrict (expandedBox a b)).map (boxFold a b) =
      ((3 : ENNReal) ^ N) • boxMeasure a b := by
  ext t ht
  rw [Measure.map_apply (measurable_boxFold hab) ht, restrict_expandedBox_eq_sum hab,
    Measure.coe_finsetSum, Finset.sum_apply]
  have h1 : ∀ s : Fin N → SignType,
      ((boxMeasure a b).map (boxCellMap a b s)) (boxFold a b ⁻¹' t) = boxMeasure a b t :=
    fun s => by
      rw [Measure.map_apply (measurable_boxCellMap s) ((measurable_boxFold hab) ht)]
      refine measure_congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
      have := boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)
      exact propext (by simp [this])
  simp only [h1, Finset.sum_const, Finset.card_univ, card_signPatterns, Measure.smul_apply,
    nsmul_eq_mul, smul_eq_mul]
  norm_num

/-- **`L^p` norms under the fold**: if `g ∈ L^p(Ω)` then `g ∘ boxFold ∈ L^p(U)` (with norm `3^{N/p}`
times larger). -/
theorem memLp_expandedBox_comp_boxFold (hab : a ≤ b) {g : (Fin N → ℝ) → E} {p : ENNReal}
    (hg : MemLp g p (boxMeasure a b)) :
    MemLp (fun x => g (boxFold a b x)) p (volume.restrict (expandedBox a b)) := by
  have hg' : MemLp g p ((volume.restrict (expandedBox a b)).map (boxFold a b)) := by
    rw [map_boxFold_restrict_expandedBox hab]
    exact hg.smul_measure (ENNReal.pow_ne_top (by simp))
  exact (memLp_map_measure_iff (hg'.aestronglyMeasurable) (measurable_boxFold hab).aemeasurable).1
    hg'

/-! ### Hamiltonians even in each momentum coordinate -/

/-- `H x p` is *even in each coordinate of the momentum* `p`: reversing the sign of one
coordinate `pᵢ` does not change the value. This is `item11` of Assumption `hprect`, the hypothesis
of the rectangular theorem. -/
def IsCoordEven (H : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∀ x p i, H x (Function.update p i (-p i)) = H x p

/-- A Hamiltonian even in each momentum coordinate is invariant under any coordinatewise
sign change `p ↦ (εᵢ pᵢ)ᵢ`, `εᵢ = ±1`. -/
theorem IsCoordEven.apply_sign {H : (Fin N → ℝ) → (Fin N → ℝ) → ℝ} (hH : IsCoordEven H)
    (x p ε : Fin N → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) : H x (fun i => ε i * p i) = H x p := by
  classical
  have key : ∀ S : Finset (Fin N),
      H x (fun i => (if i ∈ S then (-1 : ℝ) else 1) * p i) = H x p := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [← ih, ← hH x (fun i => (if i ∈ S then (-1 : ℝ) else 1) * p i) j]
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
  have hS : ε = fun i => if i ∈ Finset.univ.filter (fun i => ε i = -1) then (-1 : ℝ) else 1 := by
    funext i
    rcases hε i with h | h <;> simp [h]
  rw [hS]; exact key _

theorem boxCellSign_eq (s : Fin N → SignType) (i : Fin N) :
    boxCellSign s i = 1 ∨ boxCellSign s i = -1 := by
  unfold boxCellSign; cases s i <;> simp [cellSign1D]

theorem boxCellMap_mem_boxCell {s : Fin N → SignType} {y : Fin N → ℝ} (hy : y ∈ boxOpen a b) :
    boxCellMap a b s y ∈ boxCell a b s := by
  rw [mem_boxCell, (boxCellMap_involutive s) y]; exact hy

/-- **The integral of an even Hamiltonian over the expanded box**, as in `u:rect-extension`:
with `v̄ = v ∘ fold`, whose gradient is `σ(x) · (∇v)(fold x)` (`σ = ±1` coordinatewise), and
`H̄(x, p) = H(fold x, p)`,
`∫_U H(fold x, σ(x) g(fold x)) φ(x) dx = ∑ₛ ∫_Ω H(y, g(y)) φ(Φₛ y) dy`.
The sign `σ` disappears because `H` is even in each momentum coordinate. -/
theorem integral_expandedBox_hamiltonian_comp_boxFold (hab : a ≤ b)
    {H : (Fin N → ℝ) → (Fin N → ℝ) → ℝ} (hH : IsCoordEven H) (g : (Fin N → ℝ) → Fin N → ℝ)
    (φ : (Fin N → ℝ) → ℝ)
    (hint : ∀ s : Fin N → SignType,
      Integrable (fun y => H y (g y) * φ (boxCellMap a b s y)) (boxMeasure a b)) :
    ∫ x in expandedBox a b,
        H (boxFold a b x) (fun i => boxFoldSign a b x i * g (boxFold a b x) i) * φ x =
      ∑ s : Fin N → SignType, ∫ y, H y (g y) * φ (boxCellMap a b s y) ∂boxMeasure a b := by
  have hpt : ∀ s : Fin N → SignType, ∀ᵐ y ∂boxMeasure a b,
      H (boxFold a b (boxCellMap a b s y))
          (fun i => boxFoldSign a b (boxCellMap a b s y) i * g (boxFold a b (boxCellMap a b s y)) i)
          * φ (boxCellMap a b s y) = H y (g y) * φ (boxCellMap a b s y) := fun s => by
    filter_upwards [ae_restrict_mem (measurableSet_boxOpen a b)] with y hy
    have h1 := boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)
    have h2 := boxFoldSign_eq_boxCellSign hab (boxCellMap_mem_boxCell (s := s) hy)
    rw [h1, h2, hH.apply_sign y (g y) _ (boxCellSign_eq s)]
  have hI : IntegrableOn (fun x => H (boxFold a b x)
      (fun i => boxFoldSign a b x i * g (boxFold a b x) i) * φ x) (expandedBox a b) := by
    rw [integrableOn_expandedBox_iff hab]
    exact fun s => (hint s).congr (by filter_upwards [hpt s] with y hy; exact hy.symm)
  rw [integral_expandedBox_eq_sum hab hI]
  exact Finset.sum_congr rfl fun s _ => integral_congr_ae (hpt s)

/-- **The reflected Hamiltonian keeps the spatial Hölder bound** (`gap:extension-modulus`):
since the fold is `1`-Lipschitz and maps into the closed box, a bound
`|H x p - H y p| ≤ K p · |x - y|^ϑ` for `x, y ∈ Ω̄` (`ϑ > 0`), with any `K p ≥ 0`, holds for
`H̄(x, p) = H (fold x) p` for all `x, y ∈ ℝ^N`, with the same constant. -/
theorem reflected_holder (hab : a ≤ b) {H : (Fin N → ℝ) → (Fin N → ℝ) → ℝ} {K : (Fin N → ℝ) → ℝ}
    {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hH : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ p, |H x p - H y p| ≤ K p * ‖x - y‖ ^ ϑ)
    (hK : ∀ p, 0 ≤ K p) (x y p : Fin N → ℝ) (hx : x ∈ Icc (fun i => 2 * a i - b i)
      fun i => 2 * b i - a i) (hy : y ∈ Icc (fun i => 2 * a i - b i) fun i => 2 * b i - a i) :
    |H (boxFold a b x) p - H (boxFold a b y) p| ≤ K p * ‖x - y‖ ^ ϑ := by
  refine (hH _ (mapsTo_boxFold hab hx) _ (mapsTo_boxFold hab hy) p).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hK p)
  have := (lipschitzWith_one_boxFold hab).dist_le_mul x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at this
  exact Real.rpow_le_rpow (norm_nonneg _) this hϑ.le

end

end AnalysisBase.Domains
