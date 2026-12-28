/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.GeometricMeasure.Boxes

/-!
# The Brunn–Minkowski inequality for finite unions of boxes

This module proves the Brunn–Minkowski inequality in `ℝⁿ` (here `Fin n → ℝ`) for finite unions of
compact coordinate boxes with pairwise disjoint interiors, by the Hadwiger–Ohmann induction on the
number of boxes: split the union with a coordinate hyperplane so that the pieces carry
proportional volume, and apply the case of two boxes, which is the weighted AM–GM inequality.

## Main declarations

* `AnalysisBase.GeometricMeasure.CoordBox`: a nondegenerate compact coordinate box in `ℝⁿ`.
* `AnalysisBase.GeometricMeasure.boxUnion`, `AnalysisBase.GeometricMeasure.totalVol`: the union of
  a list of boxes and the sum of their volumes.
* `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion`: if `U` and `V` are nonempty lists of
  boxes with pairwise disjoint interiors, then
  `(vol U ^ (1 / n) + vol V ^ (1 / n)) ^ n ≤ volume (⋃ U + ⋃ V)`.

The isodiametric inequality in `Lp.HausdorffLebesgue` used to be proved from this statement by
approximating a compact set from outside by a union of grid boxes; it now comes from
`AnalysisBase.GeometricMeasure.isodiametric_inequality`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BigOperators Pointwise

noncomputable section

namespace AnalysisBase.GeometricMeasure

section BrunnMinkowski

namespace CoordBox

variable {n : ℕ}

private lemma vol_pos (B : CoordBox n) : 0 < B.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (B.lt i)

private lemma int_subset_set (B : CoordBox n) : B.int ⊆ B.set :=
  fun _ hx i hi => Ioo_subset_Icc_self (hx i hi)

private lemma isCompact_set (B : CoordBox n) : IsCompact B.set :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma volume_set (B : CoordBox n) :
    (volume : Measure (Fin n → ℝ)) B.set = ENNReal.ofReal B.vol := by
  rw [set, volume_pi_pi, vol,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (sub_pos.mpr (B.lt i)).le)]
  exact Finset.prod_congr rfl fun i _ => Real.volume_Icc

private lemma volume_int (B : CoordBox n) :
    (volume : Measure (Fin n → ℝ)) B.int = ENNReal.ofReal B.vol := by
  rw [int, volume_pi_pi, vol,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (sub_pos.mpr (B.lt i)).le)]
  exact Finset.prod_congr rfl fun i _ => Real.volume_Ioo

private def add (B₁ B₂ : CoordBox n) : CoordBox n where
  lo := fun i => B₁.lo i + B₂.lo i
  hi := fun i => B₁.hi i + B₂.hi i
  lt := fun i => add_lt_add (B₁.lt i) (B₂.lt i)

private lemma add_set_subset (B₁ B₂ : CoordBox n) :
    (B₁.add B₂).set ⊆ B₁.set + B₂.set := by
  intro x hx
  let t : Fin n → ℝ := fun i =>
    (x i - B₁.lo i - B₂.lo i) / ((B₁.hi i - B₁.lo i) + (B₂.hi i - B₂.lo i))
  let y : Fin n → ℝ := fun i => B₁.lo i + t i * (B₁.hi i - B₁.lo i)
  let z : Fin n → ℝ := fun i => B₂.lo i + t i * (B₂.hi i - B₂.lo i)
  have ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    have h1 : 0 < B₁.hi i - B₁.lo i := sub_pos.mpr (B₁.lt i)
    have h2 : 0 < B₂.hi i - B₂.lo i := sub_pos.mpr (B₂.lt i)
    have hden : 0 < (B₁.hi i - B₁.lo i) + (B₂.hi i - B₂.lo i) := by linarith
    have hxi := hx i (mem_univ i)
    simp only [add, mem_Icc] at hxi
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
  refine ⟨y, ?_, z, ?_, ?_⟩
  · intro i _
    have h1 : 0 < B₁.hi i - B₁.lo i := sub_pos.mpr (B₁.lt i)
    exact ⟨by nlinarith [(ht i).1], by nlinarith [(ht i).2]⟩
  · intro i _
    have h2 : 0 < B₂.hi i - B₂.lo i := sub_pos.mpr (B₂.lt i)
    exact ⟨by nlinarith [(ht i).1], by nlinarith [(ht i).2]⟩
  · ext i
    have hden : (B₁.hi i - B₁.lo i) + (B₂.hi i - B₂.lo i) ≠ 0 :=
      (add_pos (sub_pos.mpr (B₁.lt i)) (sub_pos.mpr (B₂.lt i))).ne'
    simp only [Pi.add_apply, y, z, t]
    field_simp [hden]
    ring

private def flip (B : CoordBox n) : CoordBox n where
  lo := fun i => -B.hi i
  hi := fun i => -B.lo i
  lt := fun i => neg_lt_neg (B.lt i)

private lemma flip_vol (B : CoordBox n) : B.flip.vol = B.vol := by
  simp only [vol, flip]
  refine Finset.prod_congr rfl fun i _ => by ring

private lemma flip_set (B : CoordBox n) : B.flip.set = -B.set := by
  ext x
  simp only [set, flip, Set.mem_neg, mem_univ_pi, mem_Icc, Pi.neg_apply]
  constructor
  · intro h i
    exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩
  · intro h i
    exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩

private lemma flip_int (B : CoordBox n) : B.flip.int = -B.int := by
  ext x
  simp only [int, flip, Set.mem_neg, mem_univ_pi, mem_Ioo, Pi.neg_apply]
  constructor
  · intro h i
    exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩
  · intro h i
    exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩

private def left (B : CoordBox n) (j : Fin n) (c : ℝ) (h : B.lo j < c) : CoordBox n where
  lo := B.lo
  hi := Function.update B.hi j (min (B.hi j) c)
  lt := fun i => by
    by_cases hij : i = j
    · subst hij; simp [Function.update_self, B.lt i, h]
    · simp [Function.update_of_ne hij, B.lt i]

private def right (B : CoordBox n) (j : Fin n) (c : ℝ) (h : c < B.hi j) : CoordBox n where
  lo := Function.update B.lo j (max (B.lo j) c)
  hi := B.hi
  lt := fun i => by
    by_cases hij : i = j
    · subst hij; simp [Function.update_self, B.lt i, h]
    · simp [Function.update_of_ne hij, B.lt i]

private lemma left_set_subset (B : CoordBox n) (j : Fin n) (c : ℝ) (h : B.lo j < c) :
    (B.left j c h).set ⊆ B.set ∩ {x | x j ≤ c} := by
  intro x hx
  refine ⟨fun i hi => ?_, ?_⟩
  · have hxi := hx i hi
    by_cases hij : i = j
    · subst hij
      simp only [left, Function.update_self, mem_Icc] at hxi
      exact ⟨hxi.1, hxi.2.trans (min_le_left _ _)⟩
    · simpa [left, Function.update_of_ne hij] using hxi
  · have hxj := hx j (mem_univ j)
    simp only [left, Function.update_self, mem_Icc] at hxj
    exact hxj.2.trans (min_le_right _ _)

private lemma right_set_subset (B : CoordBox n) (j : Fin n) (c : ℝ) (h : c < B.hi j) :
    (B.right j c h).set ⊆ B.set ∩ {x | c ≤ x j} := by
  intro x hx
  refine ⟨fun i hi => ?_, ?_⟩
  · have hxi := hx i hi
    by_cases hij : i = j
    · subst hij
      simp only [right, Function.update_self, mem_Icc] at hxi
      exact ⟨(le_max_left _ _).trans hxi.1, hxi.2⟩
    · simpa [right, Function.update_of_ne hij] using hxi
  · have hxj := hx j (mem_univ j)
    simp only [right, Function.update_self, mem_Icc] at hxj
    exact (le_max_right _ _).trans hxj.1

private lemma left_int_subset (B : CoordBox n) (j : Fin n) (c : ℝ) (h : B.lo j < c) :
    (B.left j c h).int ⊆ B.int := by
  intro x hx i hi
  have hxi := hx i hi
  by_cases hij : i = j
  · subst hij
    simp only [left, Function.update_self, mem_Ioo] at hxi
    exact ⟨hxi.1, lt_of_lt_of_le hxi.2 (min_le_left _ _)⟩
  · simpa [left, Function.update_of_ne hij] using hxi

private lemma right_int_subset (B : CoordBox n) (j : Fin n) (c : ℝ) (h : c < B.hi j) :
    (B.right j c h).int ⊆ B.int := by
  intro x hx i hi
  have hxi := hx i hi
  by_cases hij : i = j
  · subst hij
    simp only [right, Function.update_self, mem_Ioo] at hxi
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hxi.1, hxi.2⟩
  · simpa [right, Function.update_of_ne hij] using hxi

private def leftVol (B : CoordBox n) (j : Fin n) (c : ℝ) : ℝ :=
  max (min (B.hi j) c - B.lo j) 0 * ∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i)

private def rightVol (B : CoordBox n) (j : Fin n) (c : ℝ) : ℝ :=
  max (B.hi j - max (B.lo j) c) 0 * ∏ i ∈ Finset.univ.erase j, (B.hi i - B.lo i)

private lemma leftVol_eq_vol (B : CoordBox n) (j : Fin n) (c : ℝ) (h : B.lo j < c) :
    B.leftVol j c = (B.left j c h).vol := by
  have hpos : 0 < min (B.hi j) c - B.lo j := sub_pos.mpr (lt_min (B.lt j) h)
  rw [leftVol, max_eq_left hpos.le, vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [left, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma rightVol_eq_vol (B : CoordBox n) (j : Fin n) (c : ℝ) (h : c < B.hi j) :
    B.rightVol j c = (B.right j c h).vol := by
  have hpos : 0 < B.hi j - max (B.lo j) c := sub_pos.mpr (max_lt (B.lt j) h)
  rw [rightVol, max_eq_left hpos.le, vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [right, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma leftVol_add_rightVol (B : CoordBox n) (j : Fin n) (c : ℝ) :
    B.leftVol j c + B.rightVol j c = B.vol := by
  rw [leftVol, rightVol, ← add_mul, vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  have hlt := B.lt j
  rcases le_total c (B.lo j) with h1 | h1
  · rw [min_eq_right (h1.trans hlt.le), max_eq_right (by linarith), max_eq_left h1,
      max_eq_left (by linarith), zero_add]
  · rcases le_total c (B.hi j) with h2 | h2
    · rw [min_eq_right h2, max_eq_left (by linarith), max_eq_right h1,
        max_eq_left (by linarith)]
      ring
    · rw [min_eq_left h2, max_eq_left (by linarith), max_eq_right (hlt.le.trans h2),
        max_eq_right (by linarith), add_zero]

private lemma continuous_leftVol (B : CoordBox n) (j : Fin n) :
    Continuous (fun c => B.leftVol j c) := by
  unfold leftVol
  fun_prop

private lemma exists_sep_of_disjoint_int {B₁ B₂ : CoordBox n} (hd : Disjoint B₁.int B₂.int) :
    ∃ j : Fin n, B₁.hi j ≤ B₂.lo j ∨ B₂.hi j ≤ B₁.lo j := by
  by_contra h
  push Not at h
  let x : Fin n → ℝ := fun i => (max (B₁.lo i) (B₂.lo i) + min (B₁.hi i) (B₂.hi i)) / 2
  have hx1 : x ∈ B₁.int := fun i _ => by
    have hxi : x i = (max (B₁.lo i) (B₂.lo i) + min (B₁.hi i) (B₂.hi i)) / 2 := rfl
    have hlt : max (B₁.lo i) (B₂.lo i) < min (B₁.hi i) (B₂.hi i) :=
      max_lt (lt_min (B₁.lt i) (h i).2) (lt_min (h i).1 (B₂.lt i))
    have hle1 : B₁.lo i ≤ max (B₁.lo i) (B₂.lo i) := le_max_left _ _
    have hle2 : min (B₁.hi i) (B₂.hi i) ≤ B₁.hi i := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hx2 : x ∈ B₂.int := fun i _ => by
    have hxi : x i = (max (B₁.lo i) (B₂.lo i) + min (B₁.hi i) (B₂.hi i)) / 2 := rfl
    have hlt : max (B₁.lo i) (B₂.lo i) < min (B₁.hi i) (B₂.hi i) :=
      max_lt (lt_min (B₁.lt i) (h i).2) (lt_min (h i).1 (B₂.lt i))
    have hle1 : B₂.lo i ≤ max (B₁.lo i) (B₂.lo i) := le_max_right _ _
    have hle2 : min (B₁.hi i) (B₂.hi i) ≤ B₂.hi i := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp hd hx1 hx2

end CoordBox

private lemma totalVol_pos {n : ℕ} {L : List (CoordBox n)} (hne : L ≠ []) : 0 < totalVol L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons B rest =>
    simp only [totalVol, List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (rest.map CoordBox.vol).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨B', _, rfl⟩
        exact B'.vol_pos.le
    linarith [B.vol_pos]

private def splitLeft {n : ℕ} (L : List (CoordBox n)) (j : Fin n) (c : ℝ) : List (CoordBox n) :=
  L.filterMap fun B => if h : B.lo j < c then some (B.left j c h) else none

private def splitRight {n : ℕ} (L : List (CoordBox n)) (j : Fin n) (c : ℝ) : List (CoordBox n) :=
  L.filterMap fun B => if h : c < B.hi j then some (B.right j c h) else none

private lemma splitLeft_totalVol {n : ℕ} (L : List (CoordBox n)) (j : Fin n) (c : ℝ) :
    totalVol (splitLeft L j c) = (L.map (fun B => B.leftVol j c)).sum := by
  induction L with
  | nil => simp [totalVol, splitLeft]
  | cons B rest ih =>
    simp only [totalVol, splitLeft, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : B.lo j < c
    · simp only [h, ↓reduceDIte, List.map_cons, List.sum_cons, ih, B.leftVol_eq_vol j c h]
    · simp only [h, ↓reduceDIte, ih]
      have h0 : B.leftVol j c = 0 := by
        have hle : c ≤ B.lo j := le_of_not_gt h
        have hmin : min (B.hi j) c = c := min_eq_right (hle.trans (B.lt j).le)
        simp [CoordBox.leftVol, hmin, max_eq_right (by linarith : c - B.lo j ≤ 0)]
      rw [h0, zero_add]

private lemma splitRight_totalVol {n : ℕ} (L : List (CoordBox n)) (j : Fin n) (c : ℝ) :
    totalVol (splitRight L j c) = (L.map (fun B => B.rightVol j c)).sum := by
  induction L with
  | nil => simp [totalVol, splitRight]
  | cons B rest ih =>
    simp only [totalVol, splitRight, List.filterMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : c < B.hi j
    · simp only [h, ↓reduceDIte, List.map_cons, List.sum_cons, ih, B.rightVol_eq_vol j c h]
    · simp only [h, ↓reduceDIte, ih]
      have h0 : B.rightVol j c = 0 := by
        have hle : B.hi j ≤ c := le_of_not_gt h
        have hmax : max (B.lo j) c = c := max_eq_right ((B.lt j).le.trans hle)
        simp [CoordBox.rightVol, hmax, max_eq_right (by linarith : B.hi j - c ≤ 0)]
      rw [h0, zero_add]

private lemma splitLeft_add_splitRight_totalVol {n : ℕ} (L : List (CoordBox n))
    (j : Fin n) (c : ℝ) :
    totalVol (splitLeft L j c) + totalVol (splitRight L j c) = totalVol L := by
  rw [splitLeft_totalVol, splitRight_totalVol]
  induction L with
  | nil => simp [totalVol]
  | cons B rest ih =>
    simp only [totalVol, List.map_cons, List.sum_cons] at ih ⊢
    linarith [B.leftVol_add_rightVol j c]

private lemma splitLeft_pairwise {n : ℕ} {L : List (CoordBox n)}
    (hL : L.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) (j : Fin n) (c : ℝ) :
    (splitLeft L j c).Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int := by
  induction L with
  | nil => simp [splitLeft]
  | cons B rest ih =>
    rw [List.pairwise_cons] at hL
    simp only [splitLeft, List.filterMap_cons]
    by_cases h : B.lo j < c
    · simp only [h, ↓reduceDIte, List.pairwise_cons]
      refine ⟨fun B' hB' => ?_, ih hL.2⟩
      simp only [List.mem_filterMap] at hB'
      rcases hB' with ⟨B₀, hB₀, hsome⟩
      by_cases h0 : B₀.lo j < c
      · simp only [h0, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        exact (hL.1 B₀ hB₀).mono (B.left_int_subset j c h) (B₀.left_int_subset j c h0)
      · simp [h0, ↓reduceDIte] at hsome
    · simp only [h, ↓reduceDIte]
      exact ih hL.2

private lemma splitRight_pairwise {n : ℕ} {L : List (CoordBox n)}
    (hL : L.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) (j : Fin n) (c : ℝ) :
    (splitRight L j c).Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int := by
  induction L with
  | nil => simp [splitRight]
  | cons B rest ih =>
    rw [List.pairwise_cons] at hL
    simp only [splitRight, List.filterMap_cons]
    by_cases h : c < B.hi j
    · simp only [h, ↓reduceDIte, List.pairwise_cons]
      refine ⟨fun B' hB' => ?_, ih hL.2⟩
      simp only [List.mem_filterMap] at hB'
      rcases hB' with ⟨B₀, hB₀, hsome⟩
      by_cases h0 : c < B₀.hi j
      · simp only [h0, ↓reduceDIte, Option.some.injEq] at hsome
        subst hsome
        exact (hL.1 B₀ hB₀).mono (B.right_int_subset j c h) (B₀.right_int_subset j c h0)
      · simp [h0, ↓reduceDIte] at hsome
    · simp only [h, ↓reduceDIte]
      exact ih hL.2

private lemma splitLeft_boxUnion_subset {n : ℕ} (L : List (CoordBox n)) (j : Fin n) (c : ℝ) :
    boxUnion (splitLeft L j c) ⊆ boxUnion L ∩ {x | x j ≤ c} := by
  intro x hx
  simp only [boxUnion, mem_iUnion₂] at hx
  rcases hx with ⟨B', hB', hxB'⟩
  simp only [splitLeft, List.mem_filterMap] at hB'
  rcases hB' with ⟨B, hB, hsome⟩
  split_ifs at hsome with h
  · injection hsome with hEq
    subst hEq
    have hsub := B.left_set_subset j c h hxB'
    exact ⟨mem_iUnion₂.mpr ⟨B, hB, hsub.1⟩, hsub.2⟩

private lemma splitRight_boxUnion_subset {n : ℕ} (L : List (CoordBox n)) (j : Fin n) (c : ℝ) :
    boxUnion (splitRight L j c) ⊆ boxUnion L ∩ {x | c ≤ x j} := by
  intro x hx
  simp only [boxUnion, mem_iUnion₂] at hx
  rcases hx with ⟨B', hB', hxB'⟩
  simp only [splitRight, List.mem_filterMap] at hB'
  rcases hB' with ⟨B, hB, hsome⟩
  split_ifs at hsome with h
  · injection hsome with hEq
    subst hEq
    have hsub := B.right_set_subset j c h hxB'
    exact ⟨mem_iUnion₂.mpr ⟨B, hB, hsub.1⟩, hsub.2⟩

private lemma splitLeft_length_lt {n : ℕ} {L : List (CoordBox n)} {j : Fin n} {c : ℝ}
    (hex : ∃ B ∈ L, c ≤ B.lo j) : (splitLeft L j c).length < L.length := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons B rest ih =>
    simp only [splitLeft, List.filterMap_cons, List.length_cons]
    by_cases h : B.lo j < c
    · simp only [h, ↓reduceDIte, List.length_cons]
      have hex' : ∃ B' ∈ rest, c ≤ B'.lo j := by
        rcases hex with ⟨B', hB', hle⟩
        rcases List.mem_cons.mp hB' with rfl | hrest
        · linarith
        · exact ⟨B', hrest, hle⟩
      exact Nat.succ_lt_succ (ih hex')
    · simp only [h, ↓reduceDIte]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)

private lemma splitRight_length_lt {n : ℕ} {L : List (CoordBox n)} {j : Fin n} {c : ℝ}
    (hex : ∃ B ∈ L, B.hi j ≤ c) : (splitRight L j c).length < L.length := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons B rest ih =>
    simp only [splitRight, List.filterMap_cons, List.length_cons]
    by_cases h : c < B.hi j
    · simp only [h, ↓reduceDIte, List.length_cons]
      have hex' : ∃ B' ∈ rest, B'.hi j ≤ c := by
        rcases hex with ⟨B', hB', hle⟩
        rcases List.mem_cons.mp hB' with rfl | hrest
        · linarith
        · exact ⟨B', hrest, hle⟩
      exact Nat.succ_lt_succ (ih hex')
    · simp only [h, ↓reduceDIte]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)

private lemma exists_split_ratio {n : ℕ} {L : List (CoordBox n)} (hne : L ≠ [])
    (j : Fin n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ d : ℝ, totalVol (splitLeft L j d) = t * totalVol L := by
  let f : ℝ → ℝ := fun c => totalVol (splitLeft L j c)
  have hf_cont : Continuous f := by
    have heq : f = fun c => (L.map (fun B => B.leftVol j c)).sum := funext (splitLeft_totalVol L j)
    rw [heq]
    clear hne f heq
    induction L with
    | nil => simp [continuous_const]
    | cons B rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (B.continuous_leftVol j).add ih
  have hex_lo : ∃ a : ℝ, ∀ B ∈ L, a ≤ B.lo j := by
    clear hne f hf_cont
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons B rest ih =>
      rcases ih with ⟨a, ha⟩
      exact ⟨min (B.lo j) a, fun B' hB' => by
        rcases List.mem_cons.mp hB' with rfl | hr
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ha B' hr)⟩
  have hex_hi : ∃ b : ℝ, ∀ B ∈ L, B.hi j ≤ b := by
    clear hne f hf_cont hex_lo
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons B rest ih =>
      rcases ih with ⟨b, hb⟩
      exact ⟨max (B.hi j) b, fun B' hB' => by
        rcases List.mem_cons.mp hB' with rfl | hr
        · exact le_max_left _ _
        · exact (hb B' hr).trans (le_max_right _ _)⟩
  rcases hex_lo with ⟨a, ha⟩
  rcases hex_hi with ⟨b, hb⟩
  have hab : a ≤ b := by
    cases L with
    | nil => exact (hne rfl).elim
    | cons B _ =>
      have h1 := ha B List.mem_cons_self
      have h2 := hb B List.mem_cons_self
      linarith [B.lt j]
  have hfa : f a = 0 := by
    simp only [f, splitLeft_totalVol]
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
    have hle := ha B hB
    simp [CoordBox.leftVol, min_eq_right (hle.trans (B.lt j).le),
      max_eq_right (by linarith : a - B.lo j ≤ 0)]
  have hfb : f b = totalVol L := by
    have h0 : totalVol (splitRight L j b) = 0 := by
      rw [splitRight_totalVol]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
      have hle := hb B hB
      simp [CoordBox.rightVol, max_eq_right ((B.lt j).le.trans hle),
        max_eq_right (by linarith : B.hi j - b ≤ 0)]
    linarith [splitLeft_add_splitRight_totalVol L j b]
  have hmem : t * totalVol L ∈ Icc (f a) (f b) := by
    rw [hfa, hfb]
    have hv := totalVol_pos hne
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨d, _, hd⟩ := intermediate_value_Icc hab hf_cont.continuousOn hmem
  exact ⟨d, hd⟩

private lemma volume_hyperplane_eq_zero {n : ℕ} (j : Fin n) (c : ℝ) :
    (volume : Measure (Fin n → ℝ)) {x | x j = c} = 0 := by
  have heq : ({x : Fin n → ℝ | x j = c} : Set (Fin n → ℝ)) =
      Set.univ.pi (Function.update (fun _ => (Set.univ : Set ℝ)) j {c}) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hx i
      by_cases hij : i = j
      · subst hij; simp [Function.update_self, hx]
      · simp [Function.update_of_ne hij]
    · intro hx
      simpa [Function.update_self] using hx j
  rw [heq, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [Function.update_self]

private lemma brunn_minkowski_single {n : ℕ} [NeZero n] (B₁ B₂ : CoordBox n) :
    B₁.vol ^ ((1 : ℝ) / n) + B₂.vol ^ ((1 : ℝ) / n) ≤ (B₁.add B₂).vol ^ ((1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let c : Fin n → ℝ := fun i => (B₁.hi i - B₁.lo i) + (B₂.hi i - B₂.lo i)
  have hc_pos : ∀ i, 0 < c i := fun i => add_pos (sub_pos.mpr (B₁.lt i)) (sub_pos.mpr (B₂.lt i))
  have hvol_add : (B₁.add B₂).vol = ∏ i : Fin n, c i := by
    simp only [CoordBox.vol, CoordBox.add, c]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hprod_pos : 0 < ∏ i : Fin n, c i := Finset.prod_pos fun i _ => hc_pos i
  have hden_pos : 0 < (∏ i : Fin n, c i) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hprod_pos _
  rw [hvol_add, ← div_le_one hden_pos, add_div]
  have h1 : B₁.vol ^ ((1 : ℝ) / n) / (∏ i : Fin n, c i) ^ ((1 : ℝ) / n) =
      ∏ i : Fin n, ((B₁.hi i - B₁.lo i) / c i) ^ ((1 : ℝ) / n) := by
    rw [CoordBox.vol, ← Real.div_rpow (Finset.prod_nonneg fun i _ => (sub_pos.mpr (B₁.lt i)).le)
      hprod_pos.le, ← Finset.prod_div_distrib,
      Real.finsetProd_rpow _ _ (fun i _ => div_nonneg (sub_pos.mpr (B₁.lt i)).le (hc_pos i).le)]
  have h2 : B₂.vol ^ ((1 : ℝ) / n) / (∏ i : Fin n, c i) ^ ((1 : ℝ) / n) =
      ∏ i : Fin n, ((B₂.hi i - B₂.lo i) / c i) ^ ((1 : ℝ) / n) := by
    rw [CoordBox.vol, ← Real.div_rpow (Finset.prod_nonneg fun i _ => (sub_pos.mpr (B₂.lt i)).le)
      hprod_pos.le, ← Finset.prod_div_distrib,
      Real.finsetProd_rpow _ _ (fun i _ => div_nonneg (sub_pos.mpr (B₂.lt i)).le (hc_pos i).le)]
  rw [h1, h2]
  have hw_sum : ∑ _i : Fin n, ((1 : ℝ) / n) = 1 := by
    simp [hn_pos.ne']
  have ham1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n => (1 : ℝ) / n) (fun i => (B₁.hi i - B₁.lo i) / c i)
    (fun _ _ => by positivity) hw_sum
    (fun i _ => div_nonneg (sub_pos.mpr (B₁.lt i)).le (hc_pos i).le)
  have ham2 := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n => (1 : ℝ) / n) (fun i => (B₂.hi i - B₂.lo i) / c i)
    (fun _ _ => by positivity) hw_sum
    (fun i _ => div_nonneg (sub_pos.mpr (B₂.lt i)).le (hc_pos i).le)
  have hsum : (∑ i : Fin n, ((1 : ℝ) / n) * ((B₁.hi i - B₁.lo i) / c i)) +
      (∑ i : Fin n, ((1 : ℝ) / n) * ((B₂.hi i - B₂.lo i) / c i)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin n,
        ((1 : ℝ) / n) * ((B₁.hi i - B₁.lo i) / c i) +
        ((1 : ℝ) / n) * ((B₂.hi i - B₂.lo i) / c i) = (1 : ℝ) / n := by
      intro i
      have hne : c i ≠ 0 := (hc_pos i).ne'
      simp only [c] at hne ⊢
      field_simp [hne]
    simp_rw [hterm]
    exact hw_sum
  linarith

private lemma isCompact_boxUnion {n : ℕ} (L : List (CoordBox n)) : IsCompact (boxUnion L) := by
  induction L with
  | nil => simp [boxUnion]
  | cons B rest ih =>
    have heq : boxUnion (B :: rest) = B.set ∪ boxUnion rest := by
      ext x; simp [boxUnion]
    rw [heq]
    exact B.isCompact_set.union ih

private lemma brunn_minkowski_boxes {n : ℕ} [NeZero n] :
    ∀ k : ℕ, ∀ (U V : List (CoordBox n)),
      U.length + V.length ≤ k →
      U ≠ [] → V ≠ [] →
      (U.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) →
      (V.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) →
      ENNReal.ofReal ((totalVol U ^ ((1 : ℝ) / n) + totalVol V ^ ((1 : ℝ) / n)) ^ n) ≤
        (volume : Measure (Fin n → ℝ)) (boxUnion U + boxUnion V) := by
  intro k
  induction k with
  | zero =>
    intro U V hk hU _ _ _
    cases U with
    | nil => exact (hU rfl).elim
    | cons _ _ => simp at hk
  | succ k ih =>
    intro U V hk hU hV hUp hVp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hsplit_case : ∀ (A B : List (CoordBox n)),
        A.length + B.length ≤ k + 1 → 2 ≤ A.length → B ≠ [] →
        (A.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) →
        (B.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) →
        ENNReal.ofReal ((totalVol A ^ ((1 : ℝ) / n) + totalVol B ^ ((1 : ℝ) / n)) ^ n) ≤
          (volume : Measure (Fin n → ℝ)) (boxUnion A + boxUnion B) := by
      intro A B hlen hA2 hBne hAp hBp
      rcases A with _ | ⟨B₁, _ | ⟨B₂, rest⟩⟩
      · simp at hA2
      · simp at hA2
      let A' := B₁ :: B₂ :: rest
      have hd12 : Disjoint B₁.int B₂.int :=
        (List.pairwise_cons.mp hAp).1 B₂ List.mem_cons_self
      obtain ⟨j, hsep⟩ := CoordBox.exists_sep_of_disjoint_int hd12
      obtain ⟨c, hexL, hexR⟩ : ∃ c : ℝ,
          (∃ X ∈ A', c ≤ X.lo j) ∧ (∃ Y ∈ A', Y.hi j ≤ c) := by
        rcases hsep with h12 | h21
        · exact ⟨B₁.hi j, ⟨B₂, List.mem_cons_of_mem _ List.mem_cons_self, h12⟩,
            ⟨B₁, List.mem_cons_self, le_rfl⟩⟩
        · exact ⟨B₂.hi j, ⟨B₁, List.mem_cons_self, h21⟩,
            ⟨B₂, List.mem_cons_of_mem _ List.mem_cons_self, le_rfl⟩⟩
      let A₁ := splitLeft A' j c
      let A₂ := splitRight A' j c
      have hA₁_lt : A₁.length < A'.length := splitLeft_length_lt hexL
      have hA₂_lt : A₂.length < A'.length := splitRight_length_lt hexR
      have hA₁_ne : A₁ ≠ [] := by
        rcases hexR with ⟨Y, hY, hYc⟩
        intro hnil
        have hlt : Y.lo j < c := lt_of_lt_of_le (Y.lt j) hYc
        have hmem : Y.left j c hlt ∈ A₁ := by
          simp only [A₁, splitLeft, List.mem_filterMap]
          exact ⟨Y, hY, by simp [hlt, ↓reduceDIte]⟩
        rw [hnil] at hmem
        simp at hmem
      have hA₂_ne : A₂ ≠ [] := by
        rcases hexL with ⟨X, hX, hcX⟩
        intro hnil
        have hlt : c < X.hi j := lt_of_le_of_lt hcX (X.lt j)
        have hmem : X.right j c hlt ∈ A₂ := by
          simp only [A₂, splitRight, List.mem_filterMap]
          exact ⟨X, hX, by simp [hlt, ↓reduceDIte]⟩
        rw [hnil] at hmem
        simp at hmem
      have hvolA_pos : 0 < totalVol A' := totalVol_pos (List.cons_ne_nil _ _)
      have hvolA₁_pos : 0 < totalVol A₁ := totalVol_pos hA₁_ne
      have hvolA₂_pos : 0 < totalVol A₂ := totalVol_pos hA₂_ne
      have hsumA : totalVol A₁ + totalVol A₂ = totalVol A' :=
        splitLeft_add_splitRight_totalVol A' j c
      let t : ℝ := totalVol A₁ / totalVol A'
      have ht0 : 0 < t := div_pos hvolA₁_pos hvolA_pos
      have ht1 : t < 1 := (div_lt_one hvolA_pos).mpr (by linarith)
      obtain ⟨d, hd⟩ := exists_split_ratio hBne j ht0 ht1
      let B₁' := splitLeft B j d
      let B₂' := splitRight B j d
      have hB₁'_len : B₁'.length ≤ B.length := List.length_filterMap_le _ _
      have hB₂'_len : B₂'.length ≤ B.length := List.length_filterMap_le _ _
      have hvolB_pos : 0 < totalVol B := totalVol_pos hBne
      have hsumB : totalVol B₁' + totalVol B₂' = totalVol B :=
        splitLeft_add_splitRight_totalVol B j d
      have hvolB₁'_eq : totalVol B₁' = t * totalVol B := hd
      have hvolB₂'_eq : totalVol B₂' = (1 - t) * totalVol B := by linarith
      have hB₁'_ne : B₁' ≠ [] := by
        intro hnil
        have h0 : totalVol B₁' = 0 := by simp [hnil, totalVol]
        nlinarith
      have hB₂'_ne : B₂' ≠ [] := by
        intro hnil
        have h0 : totalVol B₂' = 0 := by simp [hnil, totalVol]
        nlinarith
      have hlen' : A'.length + B.length ≤ k + 1 := hlen
      have hIH1 := ih A₁ B₁' (by omega) hA₁_ne hB₁'_ne
        (splitLeft_pairwise hAp j c) (splitLeft_pairwise hBp j d)
      have hIH2 := ih A₂ B₂' (by omega) hA₂_ne hB₂'_ne
        (splitRight_pairwise hAp j c) (splitRight_pairwise hBp j d)
      let S₁ : Set (Fin n → ℝ) := boxUnion A₁ + boxUnion B₁'
      let S₂ : Set (Fin n → ℝ) := boxUnion A₂ + boxUnion B₂'
      have hS₁_meas : MeasurableSet S₁ :=
        ((isCompact_boxUnion A₁).add (isCompact_boxUnion B₁')).measurableSet
      have hS₂_meas : MeasurableSet S₂ :=
        ((isCompact_boxUnion A₂).add (isCompact_boxUnion B₂')).measurableSet
      have hS₁_sub : S₁ ⊆ boxUnion A' + boxUnion B :=
        Set.add_subset_add ((splitLeft_boxUnion_subset A' j c).trans inter_subset_left)
          ((splitLeft_boxUnion_subset B j d).trans inter_subset_left)
      have hS₂_sub : S₂ ⊆ boxUnion A' + boxUnion B :=
        Set.add_subset_add ((splitRight_boxUnion_subset A' j c).trans inter_subset_left)
          ((splitRight_boxUnion_subset B j d).trans inter_subset_left)
      have hinter_zero : (volume : Measure (Fin n → ℝ)) (S₁ ∩ S₂) = 0 := by
        refine measure_mono_null ?_ (volume_hyperplane_eq_zero j (c + d))
        intro x ⟨hx1, hx2⟩
        rcases hx1 with ⟨u1, hu1, v1, hv1, rfl⟩
        rcases hx2 with ⟨u2, hu2, v2, hv2, heq⟩
        have h1 : u1 j ≤ c := (splitLeft_boxUnion_subset A' j c hu1).2
        have h2 : v1 j ≤ d := (splitLeft_boxUnion_subset B j d hv1).2
        have h3 : c ≤ u2 j := (splitRight_boxUnion_subset A' j c hu2).2
        have h4 : d ≤ v2 j := (splitRight_boxUnion_subset B j d hv2).2
        have hxj : (u2 + v2) j = (u1 + v1) j := congrFun heq j
        simp only [Pi.add_apply] at hxj
        change u1 j + v1 j = c + d
        linarith
      have hunion_add : (volume : Measure (Fin n → ℝ)) S₁ + volume S₂ = volume (S₁ ∪ S₂) := by
        have h := measure_union_add_inter (μ := (volume : Measure (Fin n → ℝ))) S₁ hS₂_meas
        rw [hinter_zero, add_zero] at h
        exact h.symm
      have halg : (totalVol A₁ ^ ((1 : ℝ) / n) + totalVol B₁' ^ ((1 : ℝ) / n)) ^ n +
          (totalVol A₂ ^ ((1 : ℝ) / n) + totalVol B₂' ^ ((1 : ℝ) / n)) ^ n =
          (totalVol A' ^ ((1 : ℝ) / n) + totalVol B ^ ((1 : ℝ) / n)) ^ n := by
        have hA₁_eq : totalVol A₁ = t * totalVol A' := by
          simp only [t]; exact (div_mul_cancel₀ _ hvolA_pos.ne').symm
        have hA₂_eq : totalVol A₂ = (1 - t) * totalVol A' := by linarith
        have h1t : 0 < 1 - t := by linarith
        have hpow1 : (t ^ ((1 : ℝ) / n)) ^ n = t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, one_div_mul_cancel hn_pos.ne',
            Real.rpow_one]
        have hpow2 : ((1 - t) ^ ((1 : ℝ) / n)) ^ n = 1 - t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le, one_div_mul_cancel hn_pos.ne',
            Real.rpow_one]
        rw [hA₁_eq, hvolB₁'_eq, hA₂_eq, hvolB₂'_eq,
          Real.mul_rpow ht0.le hvolA_pos.le, Real.mul_rpow ht0.le hvolB_pos.le,
          Real.mul_rpow h1t.le hvolA_pos.le, Real.mul_rpow h1t.le hvolB_pos.le,
          ← mul_add, ← mul_add, mul_pow, mul_pow, hpow1, hpow2]
        ring
      have hnn1 : 0 ≤ (totalVol A₁ ^ ((1 : ℝ) / n) + totalVol B₁' ^ ((1 : ℝ) / n)) ^ n :=
        pow_nonneg (add_nonneg (Real.rpow_nonneg hvolA₁_pos.le _)
          (Real.rpow_nonneg (totalVol_pos hB₁'_ne).le _)) n
      have hnn2 : 0 ≤ (totalVol A₂ ^ ((1 : ℝ) / n) + totalVol B₂' ^ ((1 : ℝ) / n)) ^ n :=
        pow_nonneg (add_nonneg (Real.rpow_nonneg hvolA₂_pos.le _)
          (Real.rpow_nonneg (totalVol_pos hB₂'_ne).le _)) n
      calc ENNReal.ofReal ((totalVol A' ^ ((1 : ℝ) / n) + totalVol B ^ ((1 : ℝ) / n)) ^ n)
          = ENNReal.ofReal ((totalVol A₁ ^ ((1 : ℝ) / n) + totalVol B₁' ^ ((1 : ℝ) / n)) ^ n) +
            ENNReal.ofReal ((totalVol A₂ ^ ((1 : ℝ) / n) + totalVol B₂' ^ ((1 : ℝ) / n)) ^ n) := by
              rw [← halg, ENNReal.ofReal_add hnn1 hnn2]
        _ ≤ volume S₁ + volume S₂ := add_le_add hIH1 hIH2
        _ = volume (S₁ ∪ S₂) := hunion_add
        _ ≤ volume (boxUnion A' + boxUnion B) := measure_mono (union_subset hS₁_sub hS₂_sub)
    by_cases hU2 : 2 ≤ U.length
    · exact hsplit_case U V hk hU2 hV hUp hVp
    · by_cases hV2 : 2 ≤ V.length
      · have hcomm := hsplit_case V U (by omega) hV2 hU hVp hUp
        rw [add_comm (totalVol V ^ _), add_comm (boxUnion V)] at hcomm
        exact hcomm
      · rcases U with _ | ⟨B₁, _ | _⟩
        · exact (hU rfl).elim
        · rcases V with _ | ⟨B₂, _ | _⟩
          · exact (hV rfl).elim
          · have h1 : totalVol [B₁] = B₁.vol := by simp [totalVol]
            have h2 : totalVol [B₂] = B₂.vol := by simp [totalVol]
            have hu1 : boxUnion [B₁] = B₁.set := by simp [boxUnion]
            have hu2 : boxUnion [B₂] = B₂.set := by simp [boxUnion]
            rw [h1, h2, hu1, hu2]
            have hbm := brunn_minkowski_single B₁ B₂
            have hpow : (B₁.vol ^ ((1 : ℝ) / n) + B₂.vol ^ ((1 : ℝ) / n)) ^ n ≤
                (B₁.add B₂).vol := by
              have hr : ((B₁.add B₂).vol ^ ((1 : ℝ) / n)) ^ n = (B₁.add B₂).vol := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (B₁.add B₂).vol_pos.le,
                  one_div_mul_cancel hn_pos.ne', Real.rpow_one]
              rw [← hr]
              exact pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg B₁.vol_pos.le _)
                (Real.rpow_nonneg B₂.vol_pos.le _)) hbm n
            calc ENNReal.ofReal ((B₁.vol ^ ((1 : ℝ) / n) + B₂.vol ^ ((1 : ℝ) / n)) ^ n)
                ≤ ENNReal.ofReal (B₁.add B₂).vol := ENNReal.ofReal_le_ofReal hpow
              _ = volume (B₁.add B₂).set := (B₁.add B₂).volume_set.symm
              _ ≤ volume (B₁.set + B₂.set) := measure_mono (CoordBox.add_set_subset B₁ B₂)
          · simp at hV2
        · simp at hU2

/-- **Brunn–Minkowski inequality for finite unions of boxes** (Hadwiger–Ohmann): if `U` and `V`
are nonempty lists of compact coordinate boxes in `ℝⁿ` with pairwise disjoint interiors, then
`(vol U ^ (1 / n) + vol V ^ (1 / n)) ^ n` is at most the Lebesgue measure of the Minkowski sum
of the two unions, where `vol` is the total volume of the boxes in the list. -/
theorem brunn_minkowski_boxUnion {n : ℕ} [NeZero n] (U V : List (CoordBox n))
    (hU : U ≠ []) (hV : V ≠ [])
    (hUp : U.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int)
    (hVp : V.Pairwise fun B₁ B₂ => Disjoint B₁.int B₂.int) :
    ENNReal.ofReal ((totalVol U ^ ((1 : ℝ) / n) + totalVol V ^ ((1 : ℝ) / n)) ^ n) ≤
      (volume : Measure (Fin n → ℝ)) (boxUnion U + boxUnion V) :=
  brunn_minkowski_boxes (U.length + V.length) U V le_rfl hU hV hUp hVp

end BrunnMinkowski

end AnalysisBase.GeometricMeasure
