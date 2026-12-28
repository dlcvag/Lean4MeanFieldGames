/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.MeshNestedP0

/-!
# A mesh sequence on the unit interval

The case `d = 1` of the mesh sequence needed by the finite-element convergence work (a first
test of the `Mesh` structure before the general Kuhn-Freudenthal construction).
For each `k`, `intervalMesh k : Mesh 1` has the `2 ^ k` dyadic intervals
`[j / 2 ^ k, (j + 1) / 2 ^ k]` as cells. We prove: the mesh is nested
(`intervalMesh_isRefinedBy`), shape regular with constant `2` (`intervalMesh_isShapeRegular`),
and its size is at most `1 / 2 ^ k`, hence tends to `0`
(`intervalMesh_size_le`, `intervalMesh_size_tendsto`). `exists_meshSequence_one` collects these.
-/

set_option autoImplicit false

open Filter Topology

namespace NumericsBase.FiniteElements

noncomputable section

/-- The closed interval `[a, b]` as a subset of `Fin 1 → ℝ`. -/
def coordInterval (a b : ℝ) : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Icc a b

theorem mem_coordInterval {a b : ℝ} {x : Fin 1 → ℝ} :
    x ∈ coordInterval a b ↔ a ≤ x 0 ∧ x 0 ≤ b := Iff.rfl

theorem interior_coordInterval (a b : ℝ) :
    interior (coordInterval a b) = (fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ioo a b := by
  rw [coordInterval,
    ← (isOpenMap_eval (0 : Fin 1)).preimage_interior_eq_interior_preimage (continuous_apply 0),
    interior_Icc]

theorem closure_coordInterval (a b : ℝ) : closure (coordInterval a b) = coordInterval a b := by
  rw [coordInterval,
    ← (isOpenMap_eval (0 : Fin 1)).preimage_closure_eq_closure_preimage (continuous_apply 0),
    closure_Icc]

theorem frontier_coordInterval {a b : ℝ} (h : a ≤ b) :
    frontier (coordInterval a b) = (fun x : Fin 1 → ℝ => x 0) ⁻¹' {a, b} := by
  rw [frontier, closure_coordInterval, interior_coordInterval]
  ext x
  simp only [coordInterval, Set.mem_sdiff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioo,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases ha : a < x 0
    · right; exact le_antisymm h2 (not_lt.1 fun hb => h3 ⟨ha, hb⟩)
    · left; exact (le_antisymm h1 (not_lt.1 ha)).symm
  · rintro (h1 | h1)
    · exact ⟨⟨h1.ge, h1 ▸ h⟩, fun h2 => by linarith [h2.1]⟩
    · exact ⟨⟨h1 ▸ h, h1.le⟩, fun h2 => by linarith [h2.2]⟩

theorem shift_image_coordInterval (k : Fin 1 → ℤ) (a b : ℝ) :
    shift k '' coordInterval a b = coordInterval (a + k 0) (b + k 0) := by
  ext x
  simp only [Set.mem_image, mem_coordInterval]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    simp only [shift, Pi.add_apply]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨x - fun i => (k i : ℝ), ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.sub_apply]; linarith
    · simp only [Pi.sub_apply]; linarith
    · simp [shift]

theorem convex_coordInterval (a b : ℝ) : Convex ℝ (coordInterval a b) := by
  intro x hx y hy s t hs ht hst
  simp only [mem_coordInterval, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  obtain rfl : t = 1 - s := by linarith
  constructor
  · nlinarith [mul_nonneg hs (sub_nonneg.2 hx.1), mul_nonneg ht (sub_nonneg.2 hy.1)]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 hx.2), mul_nonneg ht (sub_nonneg.2 hy.2)]

theorem coordInterval_eq_singleton (a : ℝ) :
    (fun x : Fin 1 → ℝ => x 0) ⁻¹' {a} = {fun _ => a} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h; funext i; rw [Subsingleton.elim i 0]; exact h
  · rintro rfl; rfl

/-! ### The dyadic intervals -/

/-- The vertices of the `j`-th dyadic interval of level `k`: `j / 2 ^ k` and `(j + 1) / 2 ^ k`. -/
def intervalVertex (k : ℕ) (j : Fin (2 ^ k)) : Fin 2 → Fin 1 → ℝ :=
  fun m _ => ((j : ℕ) + (m : ℕ) : ℝ) / 2 ^ k

theorem intervalVertex_zero (k : ℕ) (j : Fin (2 ^ k)) (i : Fin 1) :
    intervalVertex k j 0 i = (j : ℝ) / 2 ^ k := by simp [intervalVertex]

theorem intervalVertex_one (k : ℕ) (j : Fin (2 ^ k)) (i : Fin 1) :
    intervalVertex k j 1 i = ((j : ℝ) + 1) / 2 ^ k := by simp [intervalVertex]

theorem simplexHull_intervalVertex (k : ℕ) (j : Fin (2 ^ k)) :
    simplexHull (intervalVertex k j) = coordInterval ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k) := by
  have hn : (0 : ℝ) < 2 ^ k := by positivity
  apply Set.Subset.antisymm
  · apply convexHull_min
    · have h0 : intervalVertex k j 0 ∈ coordInterval ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k) := by
        rw [mem_coordInterval, intervalVertex_zero]
        refine ⟨le_rfl, ?_⟩
        gcongr; linarith
      have h1 : intervalVertex k j 1 ∈ coordInterval ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k) := by
        rw [mem_coordInterval, intervalVertex_one]
        refine ⟨?_, le_rfl⟩
        gcongr; linarith
      rintro _ ⟨m, rfl⟩
      fin_cases m
      · exact h0
      · exact h1
    · exact convex_coordInterval _ _
  · intro x hx
    rw [mem_coordInterval] at hx
    set a : ℝ := (j : ℝ) / 2 ^ k with ha
    set b : ℝ := ((j : ℝ) + 1) / 2 ^ k with hb
    have hab : a < b := by rw [ha, hb]; gcongr; linarith
    have hv0 : intervalVertex k j 0 = fun _ => a := by funext i; simp [intervalVertex_zero, ha]
    have hv1 : intervalVertex k j 1 = fun _ => b := by funext i; simp [intervalVertex_one, hb]
    have hseg : x ∈ segment ℝ (intervalVertex k j 0) (intervalVertex k j 1) := by
      refine ⟨(b - x 0) / (b - a), (x 0 - a) / (b - a), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith [hx.2]) (by linarith)
      · exact div_nonneg (by linarith [hx.1]) (by linarith)
      · field_simp; ring
      · funext i
        rw [Subsingleton.elim i 0, hv0, hv1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
    exact (segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)) hseg

/-- The common frontier of two grid intervals `[p / n, (p + 1) / n]` and `[q / n, (q + 1) / n]`
whose left ends differ by an integer other than `0`. -/
theorem interval_conforming_aux (n p q : ℝ) (hn : 0 < n)
    (hq : q = p + 1 ∨ q = p - 1 ∨ p + 2 ≤ q ∨ q + 2 ≤ p) :
    ∃ S : Set (Fin 2),
      (fun x : Fin 1 → ℝ => x 0) ⁻¹' ({p / n, (p + 1) / n} ∩ {q / n, (q + 1) / n}) =
        convexHull ℝ ((fun (m : Fin 2) (_ : Fin 1) => (p + (m : ℕ)) / n) '' S) := by
  have key : ∀ s t : ℝ, s < t → s / n < t / n := fun s t h => div_lt_div_of_pos_right h hn
  rcases hq with h | h | h | h
  · refine ⟨{1}, ?_⟩
    have : ({p / n, (p + 1) / n} ∩ {q / n, (q + 1) / n} : Set ℝ) = {(p + 1) / n} := by
      subst h
      have h1 := key p (p + 1) (by linarith)
      have h2 := key (p + 1) (p + 1 + 1) (by linarith)
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h3 | h3, h4 | h4⟩ <;> linarith
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    rw [this, Set.image_singleton, convexHull_singleton, coordInterval_eq_singleton]
    congr 1; funext i; simp
  · refine ⟨{0}, ?_⟩
    have : ({p / n, (p + 1) / n} ∩ {q / n, (q + 1) / n} : Set ℝ) = {p / n} := by
      subst h
      have h1 := key (p - 1) p (by linarith)
      have h2 := key p (p + 1) (by linarith)
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        sub_add_cancel]
      constructor
      · rintro ⟨h3 | h3, h4 | h4⟩ <;> linarith
      · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
    rw [this, Set.image_singleton, convexHull_singleton, coordInterval_eq_singleton]
    congr 1; funext i; simp
  · refine ⟨∅, ?_⟩
    have : ({p / n, (p + 1) / n} ∩ {q / n, (q + 1) / n} : Set ℝ) = ∅ := by
      have h1 := key (p + 1) q (by linarith)
      have h2 := key p (p + 1) (by linarith)
      have h3 := key q (q + 1) (by linarith)
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h4 | h4, h5 | h5⟩ <;> linarith
    rw [this]; simp
  · refine ⟨∅, ?_⟩
    have : ({p / n, (p + 1) / n} ∩ {q / n, (q + 1) / n} : Set ℝ) = ∅ := by
      have h1 := key (q + 1) p (by linarith)
      have h2 := key p (p + 1) (by linarith)
      have h3 := key q (q + 1) (by linarith)
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h4 | h4, h5 | h5⟩ <;> linarith
    rw [this]; simp

/-- The `k`-th dyadic mesh of the unit interval: the cells `[j / 2 ^ k, (j + 1) / 2 ^ k]`,
`j < 2 ^ k`. -/
def intervalMesh (k : ℕ) : Mesh 1 where
  card := 2 ^ k
  vertex := intervalVertex k
  affineIndependent := by
    intro j
    have h : intervalVertex k j = ![intervalVertex k j 0, intervalVertex k j 1] := by
      funext m; fin_cases m <;> rfl
    rw [h]
    apply affineIndependent_of_ne
    intro heq
    have := congrFun heq 0
    rw [intervalVertex_zero, intervalVertex_one] at this
    have hn : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_left_inj' hn.ne'] at this
    linarith
  cover := by
    ext x
    simp only [Set.mem_iUnion, simplexHull_intervalVertex, mem_coordInterval, Set.mem_Icc]
    have hn : (0 : ℝ) < 2 ^ k := by positivity
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj : (j : ℝ) + 1 ≤ 2 ^ k := by
        have : (j : ℕ) + 1 ≤ 2 ^ k := j.2
        exact_mod_cast this
      have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have e1 : (0 : ℝ) ≤ (j : ℝ) / 2 ^ k := by positivity
      have e2 : ((j : ℝ) + 1) / 2 ^ k ≤ 1 := by rw [div_le_one hn]; exact hj
      constructor
      · intro i; rw [Subsingleton.elim i 0]; simpa using e1.trans h1
      · intro i; rw [Subsingleton.elim i 0]; simpa using h2.trans e2
    · rintro ⟨h1, h2⟩
      have x0 : 0 ≤ x 0 := h1 0
      have x1 : x 0 ≤ 1 := h2 0
      by_cases hx : x 0 = 1
      · refine ⟨⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩, ?_, ?_⟩
        · rw [hx, div_le_one hn]
          have h := Nat.one_le_two_pow (n := k)
          rw [Nat.cast_sub h]; push_cast; linarith
        · rw [hx]
          have h := Nat.one_le_two_pow (n := k)
          have : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by rw [Nat.cast_sub h]; push_cast; ring
          change _ ≤ _
          rw [this]; simp [hn.ne']
      · have hlt : x 0 < 1 := lt_of_le_of_ne x1 hx
        have hfl : ⌊x 0 * 2 ^ k⌋₊ < 2 ^ k := by
          rw [Nat.floor_lt (by positivity)]
          push_cast
          nlinarith
        refine ⟨⟨⌊x 0 * 2 ^ k⌋₊, hfl⟩, ?_, ?_⟩
        · change ((⌊x 0 * 2 ^ k⌋₊ : ℕ) : ℝ) / 2 ^ k ≤ x 0
          rw [div_le_iff₀ hn]
          exact Nat.floor_le (by positivity)
        · change x 0 ≤ (((⌊x 0 * 2 ^ k⌋₊ : ℕ) : ℝ) + 1) / 2 ^ k
          rw [le_div_iff₀ hn]
          exact (Nat.lt_floor_add_one _).le
  interior_disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    have hn : (0 : ℝ) < 2 ^ k := by positivity
    simp only [simplexHull_intervalVertex, interior_coordInterval, Set.mem_preimage,
      Set.mem_Ioo] at hx hy
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      have h3 : ((i : ℝ) + 1) / 2 ^ k ≤ (j : ℝ) / 2 ^ k := by gcongr
      linarith [hx.2, hy.1]
    · have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      have h3 : ((j : ℝ) + 1) / 2 ^ k ≤ (i : ℝ) / 2 ^ k := by gcongr
      linarith [hx.1, hy.2]
  conforming := by
    intro i j m him
    have hn : (0 : ℝ) < 2 ^ k := by positivity
    have hi : (i : ℕ) < 2 ^ k := i.2
    have hj : (j : ℕ) < 2 ^ k := j.2
    set J : ℤ := ((j : ℕ) : ℤ) + m 0 * (2 ^ k : ℕ) with hJ
    have hne : J ≠ ((i : ℕ) : ℤ) := by
      intro h
      have hi' : ((i : ℕ) : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast hi
      have hj' : ((j : ℕ) : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast hj
      have hN : (0 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast hi.trans_le' (Nat.zero_le _)
      rcases lt_trichotomy (m 0) 0 with h0 | h0 | h0
      · nlinarith [Nat.cast_nonneg (α := ℤ) (j : ℕ), Nat.cast_nonneg (α := ℤ) (i : ℕ)]
      · rw [hJ, h0] at h
        simp only [zero_mul, add_zero] at h
        rcases him with h1 | h1
        · exact h1 (Fin.ext (by exact_mod_cast h.symm))
        · apply h1; funext l; rw [Subsingleton.elim l 0]; exact h0
      · nlinarith [Nat.cast_nonneg (α := ℤ) (j : ℕ), Nat.cast_nonneg (α := ℤ) (i : ℕ)]
    have hcases : ((J : ℝ) = ((i : ℕ) : ℝ) + 1 ∨ (J : ℝ) = ((i : ℕ) : ℝ) - 1 ∨
        ((i : ℕ) : ℝ) + 2 ≤ (J : ℝ) ∨ (J : ℝ) + 2 ≤ ((i : ℕ) : ℝ)) := by
      have : J = (i : ℕ) + 1 ∨ J = (i : ℕ) - 1 ∨ (i : ℕ) + 2 ≤ J ∨ J + 2 ≤ (i : ℕ) := by omega
      rcases this with h | h | h | h
      · left; exact_mod_cast h
      · right; left; exact_mod_cast h
      · right; right; left; exact_mod_cast h
      · right; right; right; exact_mod_cast h
    have e1 : ((j : ℕ) : ℝ) / 2 ^ k + (m 0 : ℝ) = (J : ℝ) / 2 ^ k := by
      rw [hJ]; push_cast; field_simp
    have e2 : (((j : ℕ) : ℝ) + 1) / 2 ^ k + (m 0 : ℝ) = ((J : ℝ) + 1) / 2 ^ k := by
      rw [hJ]; push_cast; field_simp; ring
    change ∃ S : Set (Fin 2), frontier (simplexHull (intervalVertex k i)) ∩
      frontier (shift m '' simplexHull (intervalVertex k j)) =
        convexHull ℝ (intervalVertex k i '' S)
    rw [simplexHull_intervalVertex, simplexHull_intervalVertex, shift_image_coordInterval, e1, e2,
      frontier_coordInterval (by gcongr; linarith),
      frontier_coordInterval (by gcongr; linarith), ← Set.preimage_inter]
    exact interval_conforming_aux (2 ^ k) _ _ hn hcases

/-! ### Properties of the sequence -/

theorem intervalMesh_cell_eq (k : ℕ) (j : Fin (intervalMesh k).card) :
    (intervalMesh k).cell j = coordInterval ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k) :=
  simplexHull_intervalVertex k j

/-- A point lies in the `j`-th cell of level `k` iff `j ≤ 2 ^ k x ≤ j + 1`. -/
theorem mem_intervalMesh_cell (k : ℕ) (j : Fin (intervalMesh k).card) (x : Fin 1 → ℝ) :
    x ∈ (intervalMesh k).cell j ↔ (j : ℝ) ≤ x 0 * 2 ^ k ∧ x 0 * 2 ^ k ≤ (j : ℝ) + 1 := by
  have hn : (0 : ℝ) < 2 ^ k := by positivity
  rw [intervalMesh_cell_eq, mem_coordInterval, div_le_iff₀ hn, le_div_iff₀ hn]

theorem euclideanNorm_fin_one (p : Fin 1 → ℝ) : euclideanNorm p = |p 0| := by
  simp [euclideanNorm, dotProduct, Real.sqrt_mul_self_eq_abs]

/-- Every cell of `intervalMesh k` has diameter at most `1 / 2 ^ k`. -/
theorem intervalMesh_diam_le (k : ℕ) (j : Fin (intervalMesh k).card) :
    (intervalMesh k).diam j ≤ 1 / 2 ^ k := by
  have hn : (0 : ℝ) < 2 ^ k := by positivity
  apply ciSup_le
  rintro ⟨a, b⟩
  change euclideanNorm (intervalVertex k j a - intervalVertex k j b) ≤ 1 / 2 ^ k
  rw [euclideanNorm_fin_one]
  simp only [Pi.sub_apply, intervalVertex]
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn]
  have ha : ((a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 a.2
  have hb : ((b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 b.2
  have ha' : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
  have hb' : (0 : ℝ) ≤ (b : ℕ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem intervalMesh_diam_nonneg (k : ℕ) (j : Fin (intervalMesh k).card) :
    0 ≤ (intervalMesh k).diam j :=
  Real.iSup_nonneg fun _ => by
    unfold euclideanNorm; exact Real.sqrt_nonneg _

/-- The mesh size of `intervalMesh k` is at most `1 / 2 ^ k`. -/
theorem intervalMesh_size_le (k : ℕ) : (intervalMesh k).size ≤ 1 / 2 ^ k := by
  have : Nonempty (Fin (intervalMesh k).card) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
  exact ciSup_le fun j => intervalMesh_diam_le k j

theorem intervalMesh_size_nonneg (k : ℕ) : 0 ≤ (intervalMesh k).size :=
  Real.iSup_nonneg fun j => intervalMesh_diam_nonneg k j

/-- The mesh sizes tend to `0`. -/
theorem intervalMesh_size_tendsto : Tendsto (fun k => (intervalMesh k).size) atTop (𝓝 0) := by
  refine squeeze_zero intervalMesh_size_nonneg intervalMesh_size_le ?_
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

/-- Every mesh of the sequence is shape regular with constant `2`. -/
theorem intervalMesh_isShapeRegular (k : ℕ) : (intervalMesh k).IsShapeRegular 2 := by
  refine ⟨by norm_num, fun i => ?_⟩
  have hn : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨fun _ => ((i : ℝ) + 1 / 2) / 2 ^ k, fun y hy => ?_⟩
  rw [intervalMesh_cell_eq, mem_coordInterval]
  have h1 := intervalMesh_diam_le k i
  rw [euclideanNorm_fin_one, abs_le] at hy
  have h2 : (intervalMesh k).diam i / 2 ≤ 1 / 2 ^ k / 2 := by linarith
  have e1 : ((i : ℝ) + 1 / 2) / 2 ^ k - 1 / 2 ^ k / 2 = (i : ℝ) / 2 ^ k := by field_simp; ring
  have e2 : ((i : ℝ) + 1 / 2) / 2 ^ k + 1 / 2 ^ k / 2 = ((i : ℝ) + 1) / 2 ^ k := by
    field_simp; ring
  simp only [Pi.sub_apply] at hy
  constructor <;> linarith [hy.1, hy.2]

/-- Nestedness: `intervalMesh (k + 1)` refines `intervalMesh k`. -/
theorem intervalMesh_isRefinedBy (k : ℕ) : (intervalMesh k).IsRefinedBy (intervalMesh (k + 1)) := by
  intro i
  refine ⟨{j | (j : ℕ) = 2 * i ∨ (j : ℕ) = 2 * i + 1}, ?_⟩
  have hi : (i : ℕ) < 2 ^ k := i.2
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hc : (intervalMesh (k + 1)).card = 2 ^ (k + 1) := rfl
  have hpowR : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    rw [mem_intervalMesh_cell] at hx
    by_cases hmid : x 0 * 2 ^ k ≤ (i : ℝ) + 1 / 2
    · refine ⟨⟨2 * i, by rw [hc]; omega⟩, Or.inl rfl, ?_⟩
      rw [mem_intervalMesh_cell, hpowR]
      push_cast
      constructor <;> linarith [hx.1]
    · refine ⟨⟨2 * i + 1, by rw [hc]; omega⟩, Or.inr rfl, ?_⟩
      rw [mem_intervalMesh_cell, hpowR]
      push_cast
      constructor <;> linarith [hx.2]
  · rintro ⟨j, hj, hx⟩
    rw [mem_intervalMesh_cell, hpowR] at hx
    rw [mem_intervalMesh_cell]
    rcases hj with hj | hj
    · rw [hj] at hx; push_cast at hx; constructor <;> linarith [hx.1, hx.2]
    · rw [hj] at hx; push_cast at hx; constructor <;> linarith [hx.1, hx.2]

/-- **A mesh sequence on the unit interval.** There are meshes `T k : Mesh 1` that are nested,
shape regular with the constant `2` (which exceeds `1`), and whose mesh size tends to `0`: exactly
the three hypotheses of the paper's `MeshSequenceHypothesis` for `d = 1`. -/
theorem exists_meshSequence_one :
    ∃ T : ℕ → Mesh 1, (∀ k, (T k).IsShapeRegular 2) ∧ (∀ k, (T k).IsRefinedBy (T (k + 1))) ∧
      Tendsto (fun k => (T k).size) atTop (𝓝 0) :=
  ⟨intervalMesh, intervalMesh_isShapeRegular, intervalMesh_isRefinedBy,
    intervalMesh_size_tendsto⟩

end

end NumericsBase.FiniteElements
