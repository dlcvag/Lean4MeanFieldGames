/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.Mesh

/-!
# Geometry and measure decomposition of periodic simplicial meshes

Basic topological, convex, metric, and measure-theoretic properties of a conforming periodic
simplicial mesh `T : Mesh d` on the closed unit cube `Set.Icc (0 : Fin d → ℝ) 1`:

1. Each cell is compact, convex, and measurable, with nonempty interior and positive finite volume.
2. Each cell frontier has Lebesgue measure zero.
3. Almost every point of `[0, 1]^d` belongs to the interior of a unique cell; Lebesgue and Bochner
   integrals over `[0, 1]^d` decompose as finite sums over cells, and restricted Lebesgue measure
   on the half-open cube `[0, 1)^d` agrees with that on `[0, 1]^d`.
4. Distinct cells, as well as cells and nonzero integer translates of cells, intersect inside both
   frontiers.
5. The extreme points of an affinely independent simplex are its vertices, and by conformity the
   intersection of a cell with another cell or an integer translate of a cell is the convex hull of
   their shared vertices.
6. Any two points of cell `i` are at Euclidean distance at most `T.diam i ≤ T.size`.
7. Every mesh has `1 ≤ T.card`; when `1 ≤ d`, `0 < T.size`, while for `d = 0`, `T.card = 1` and
   `T.size = 0`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NumericsBase.FiniteElements

noncomputable section

/-! ### Private Euclidean and translation helpers -/

private theorem euclideanNorm_eq_toLp_norm {d : ℕ} (p : Fin d → ℝ) :
    euclideanNorm p = ‖WithLp.toLp (2 : ℝ≥0∞) p‖ := by
  rw [euclideanNorm, PiLp.norm_eq_of_L2]
  congr 1
  simp [dotProduct, sq]

private theorem euclideanNorm_zero (d : ℕ) : euclideanNorm (0 : Fin d → ℝ) = 0 := by
  rw [euclideanNorm_eq_toLp_norm, WithLp.toLp_zero, norm_zero]

private theorem euclideanNorm_pos_of_ne_zero {d : ℕ} {p : Fin d → ℝ} (hp : p ≠ 0) :
    0 < euclideanNorm p := by
  rw [euclideanNorm_eq_toLp_norm, norm_pos_iff]
  intro h
  exact hp (WithLp.toLp_injective (2 : ℝ≥0∞) h)

private theorem euclideanNorm_sub_comm {d : ℕ} (x y : Fin d → ℝ) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  let L := (WithLp.linearEquiv (2 : ℝ≥0∞) ℝ (Fin d → ℝ)).symm
  rw [euclideanNorm_eq_toLp_norm, euclideanNorm_eq_toLp_norm]
  change ‖L (x - y)‖ = ‖L (y - x)‖
  rw [map_sub, map_sub, norm_sub_rev]

private theorem convex_closedBall_euclideanNorm {d : ℕ} (c : Fin d → ℝ) (r : ℝ) :
    Convex ℝ {x : Fin d → ℝ | euclideanNorm (x - c) ≤ r} := by
  let L : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv (2 : ℝ≥0∞) ℝ (Fin d → ℝ)).symm.toLinearMap
  have hset : {x : Fin d → ℝ | euclideanNorm (x - c) ≤ r} =
      L ⁻¹' Metric.closedBall (L c) r := by
    ext x
    simp [L, euclideanNorm_eq_toLp_norm, dist_eq_norm]
  rw [hset]
  exact (convex_closedBall (L c) r).linear_preimage L

private def shiftAffineEquiv {d : ℕ} (k : Fin d → ℤ) : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
  AffineEquiv.constVAdd ℝ (Fin d → ℝ) (fun m => (k m : ℝ))

private theorem shift_eq_shiftAffineEquiv {d : ℕ} (k : Fin d → ℤ) :
    (shift k : (Fin d → ℝ) → (Fin d → ℝ)) = (shiftAffineEquiv k).toAffineMap := by
  ext x m
  simp [shift, shiftAffineEquiv, add_comm]

private def shiftHomeomorph {d : ℕ} (k : Fin d → ℤ) : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
  Homeomorph.addRight (fun m => (k m : ℝ))

private theorem shift_eq_shiftHomeomorph {d : ℕ} (k : Fin d → ℤ) :
    (shift k : (Fin d → ℝ) → (Fin d → ℝ)) = shiftHomeomorph k :=
  rfl

@[simp]
private theorem shift_zero {d : ℕ} (x : Fin d → ℝ) : shift (0 : Fin d → ℤ) x = x := by
  ext m
  simp [shift]

private theorem shift_image_zero {d : ℕ} (s : Set (Fin d → ℝ)) :
    shift (0 : Fin d → ℤ) '' s = s := by
  ext x
  simp

private theorem shift_neg_shift {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    shift k (shift (-k) x) = x := by
  ext m
  simp [shift]

private theorem shift_injective {d : ℕ} (k : Fin d → ℤ) : Function.Injective (shift k) :=
  (shiftHomeomorph k).injective

private theorem shift_image_convexHull {d : ℕ} (k : Fin d → ℤ) (s : Set (Fin d → ℝ)) :
    shift k '' convexHull ℝ s = convexHull ℝ (shift k '' s) := by
  rw [shift_eq_shiftAffineEquiv, AffineMap.image_convexHull]

/-! ### 1. Cell compactness, convexity, measurability, interior, and volume -/

/-- Each cell of a mesh is compact. -/
theorem Mesh.isCompact_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    IsCompact (T.cell i) :=
  (Set.finite_range (T.vertex i)).isCompact_convexHull ℝ

/-- Each cell of a mesh is convex. -/
theorem Mesh.convex_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    Convex ℝ (T.cell i) :=
  convex_convexHull ℝ (Set.range (T.vertex i))

/-- Each cell of a mesh is Borel measurable. -/
theorem Mesh.measurableSet_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    MeasurableSet (T.cell i) :=
  (T.isCompact_cell i).isClosed.measurableSet

/-- Each cell of a mesh has nonempty interior. -/
theorem Mesh.interior_cell_nonempty {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    (interior (T.cell i)).Nonempty := by
  rw [Mesh.cell, simplexHull, interior_convexHull_nonempty_iff_affineSpan_eq_top,
    (T.affineIndependent i).affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

/-- Each cell of a mesh has strictly positive Lebesgue volume. -/
theorem Mesh.volume_cell_pos {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    0 < volume (T.cell i) :=
  (isOpen_interior.measure_pos volume (T.interior_cell_nonempty i)).trans_le
    (measure_mono interior_subset)

/-- Each cell of a mesh has finite Lebesgue volume. -/
theorem Mesh.volume_cell_lt_top {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    volume (T.cell i) < ⊤ :=
  (T.isCompact_cell i).measure_lt_top

/-! ### 2. Null cell frontiers -/

/-- The frontier of each cell of a mesh has Lebesgue measure zero. -/
theorem Mesh.volume_frontier_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    volume (frontier (T.cell i)) = 0 :=
  (T.convex_cell i).addHaar_frontier volume

/-! ### 3. Almost-everywhere cell interiors and integral decomposition -/

private theorem volume_restrict_interior_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    volume.restrict (interior (T.cell i)) = volume.restrict (T.cell i) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.mpr interior_subset]
  · have hsub : T.cell i \ interior (T.cell i) ⊆ frontier (T.cell i) :=
      fun _ hx => ⟨subset_closure hx.1, hx.2⟩
    exact measure_mono_null hsub (T.volume_frontier_cell i)

private theorem volume_restrict_Icc_eq_sum_cell {d : ℕ} (T : Mesh d) :
    volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) =
      ∑ i : Fin T.card, volume.restrict (T.cell i) := by
  have hae : (⋃ i : Fin T.card, interior (T.cell i)) =ᵐ[volume]
      Set.Icc (0 : Fin d → ℝ) 1 := by
    rw [← T.cover]
    change (⋃ i : Fin T.card, interior (T.cell i)) =ᵐ[volume] (⋃ i : Fin T.card, T.cell i)
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : (⋃ i : Fin T.card, interior (T.cell i)) ⊆ ⋃ i : Fin T.card, T.cell i :=
        Set.iUnion_mono fun _ => interior_subset
      simp [Set.sdiff_eq_empty.mpr hsub]
    · have hsub : (⋃ i : Fin T.card, T.cell i) \ (⋃ i : Fin T.card, interior (T.cell i)) ⊆
          ⋃ i : Fin T.card, frontier (T.cell i) := by
        rintro x ⟨hxU, hxI⟩
        rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
        exact Set.mem_iUnion.mpr
          ⟨i, subset_closure hxi, fun hxi_int => hxI (Set.mem_iUnion.mpr ⟨i, hxi_int⟩)⟩
      exact measure_mono_null hsub (measure_iUnion_null fun i => T.volume_frontier_cell i)
  have hdisj : Pairwise fun i j => Disjoint (interior (T.cell i)) (interior (T.cell j)) :=
    T.interior_disjoint
  rw [← Measure.restrict_congr_set hae,
    Measure.restrict_iUnion hdisj (fun _ => isOpen_interior.measurableSet),
    Measure.sum_fintype]
  congr 1
  funext i
  exact volume_restrict_interior_cell T i

/-- Almost every point of the closed unit cube lies in the interior of a unique cell. -/
theorem Mesh.ae_existsUnique_mem_interior_cell {d : ℕ} (T : Mesh d) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0 : Fin d → ℝ) 1),
      ∃! i : Fin T.card, x ∈ interior (T.cell i) := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun x hx => ?_)
    (measure_iUnion_null fun i => T.volume_frontier_cell i)
  by_contra hxF
  apply hx
  intro hx_cube
  have hxU : x ∈ ⋃ i : Fin T.card, T.cell i := by
    simpa only [Mesh.cell, T.cover] using hx_cube
  rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
  have hxi_int : x ∈ interior (T.cell i) := by
    by_contra hni
    exact hxF (Set.mem_iUnion.mpr ⟨i, subset_closure hxi, hni⟩)
  refine ⟨i, hxi_int, fun j hxj => ?_⟩
  by_contra hji
  exact Set.disjoint_left.mp (T.interior_disjoint j i hji) hxj hxi_int

/-- The Lebesgue integral of any nonnegative extended-real function over the closed unit cube
equals the sum over all cells of its Lebesgue integrals over the cells. -/
theorem Mesh.setLIntegral_Icc_eq_sum_cell {d : ℕ} (T : Mesh d)
    (f : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, f x) =
      ∑ i : Fin T.card, ∫⁻ x in T.cell i, f x := by
  rw [volume_restrict_Icc_eq_sum_cell T, lintegral_finsetSum_measure]

/-- For any function integrable on the closed unit cube into a real normed space, the Bochner
integral over `[0, 1]^d` equals the sum over all cells of the cell integrals. -/
theorem Mesh.setIntegral_Icc_eq_sum_cell {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Mesh d)
    {f : (Fin d → ℝ) → E} (hf : IntegrableOn f (Set.Icc (0 : Fin d → ℝ) 1) volume) :
    (∫ x in Set.Icc (0 : Fin d → ℝ) 1, f x) =
      ∑ i : Fin T.card, ∫ x in T.cell i, f x := by
  have hcell_sub : ∀ i : Fin T.card, T.cell i ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
    intro i
    rw [← T.cover]
    exact Set.subset_iUnion (fun j => simplexHull (T.vertex j)) i
  rw [volume_restrict_Icc_eq_sum_cell T]
  exact integral_finsetSum_measure fun i _ => hf.mono_set (hcell_sub i)

/-- Restricted Lebesgue measure on the half-open unit cube `[0, 1)^d` equals restricted Lebesgue
measure on the closed unit cube `[0, 1]^d`. Consequently, Bochner integrals, Lebesgue integrals,
`IntegrableOn`, `MemLp`, and almost-everywhere predicates over `[0, 1)^d` and `[0, 1]^d` agree. -/
theorem volume_restrict_unitCube_Ico_eq_Icc (d : ℕ) :
    volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1) =
      volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) := by
  have hcube : Set.Icc (0 : Fin d → ℝ) 1 =
      Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [Pi.le_def]
  rw [hcube]
  apply Measure.restrict_congr_set
  simpa only [volume_pi] using
    (Measure.ae_eq_set_pi (I := Set.univ) (μ := fun _ : Fin d => (volume : Measure ℝ))
      (s := fun _ => Set.Ico (0 : ℝ) 1) (t := fun _ => Set.Icc (0 : ℝ) 1)
      (fun _ _ => Ico_ae_eq_Icc))

/-! ### 4. Frontier intersections of distinct and translated cells -/

private theorem closed_convex_inter_eq_frontier_inter {d : ℕ} {s t : Set (Fin d → ℝ)}
    (hs_cl : IsClosed s) (ht_cl : IsClosed t)
    (hs_conv : Convex ℝ s) (ht_conv : Convex ℝ t)
    (hs_int : (interior s).Nonempty) (ht_int : (interior t).Nonempty)
    (hdisj : Disjoint (interior s) (interior t)) :
    s ∩ t = frontier s ∩ frontier t := by
  have hs_eq : closure (interior s) = s := by
    rw [hs_conv.closure_interior_eq_closure_of_nonempty_interior hs_int, hs_cl.closure_eq]
  have ht_eq : closure (interior t) = t := by
    rw [ht_conv.closure_interior_eq_closure_of_nonempty_interior ht_int, ht_cl.closure_eq]
  have hdisj_st : Disjoint (interior s) t := by
    rw [← ht_eq]
    exact hdisj.closure_right isOpen_interior
  have hdisj_ts : Disjoint s (interior t) := by
    rw [← hs_eq]
    exact hdisj.closure_left isOpen_interior
  apply Set.Subset.antisymm
  · rintro x ⟨hxs, hxt⟩
    exact ⟨⟨subset_closure hxs, fun hxi => Set.disjoint_left.mp hdisj_st hxi hxt⟩,
      ⟨subset_closure hxt, fun hxt_int => Set.disjoint_right.mp hdisj_ts hxt_int hxs⟩⟩
  · exact Set.inter_subset_inter
      (frontier_subset_closure.trans_eq hs_cl.closure_eq)
      (frontier_subset_closure.trans_eq ht_cl.closure_eq)

private theorem mem_Ioo_of_mem_interior_unitCube {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ interior (Set.Icc (0 : Fin d → ℝ) 1)) (m : Fin d) :
    0 < x m ∧ x m < 1 := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨ε, hε, hball⟩
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := half_lt_self hε
  have hnorm : ‖(Pi.single m δ : Fin d → ℝ)‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
    intro n
    by_cases hnm : n = m
    · subst hnm; simp [abs_of_pos hδ_pos]
    · simp [hnm, hδ_pos.le]
  have hsub : x - Pi.single m δ ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact lt_of_le_of_lt hnorm hδ_lt
  have hadd : x + Pi.single m δ ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt hnorm hδ_lt
  have h0 := hsub.1 m
  have h1 := hadd.2 m
  simp only [Pi.zero_apply, Pi.one_apply, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at h0 h1
  exact ⟨by linarith, by linarith⟩

private theorem cell_subset_unitCube {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    T.cell i ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
  rw [← T.cover]
  exact Set.subset_iUnion (fun j => simplexHull (T.vertex j)) i

private theorem disjoint_interior_cell_shift_cell {d : ℕ} (T : Mesh d)
    {i j : Fin T.card} {k : Fin d → ℤ} (h : i ≠ j ∨ k ≠ 0) :
    Disjoint (interior (T.cell i)) (interior (shift k '' T.cell j)) := by
  by_cases hk : k = 0
  · subst hk
    rcases h with hij | hk0
    · simpa [shift_image_zero, Mesh.cell] using T.interior_disjoint i j hij
    · exact absurd rfl hk0
  · have hm_ex : ∃ m : Fin d, k m ≠ 0 := by
      by_contra hall
      exact hk (funext fun m => Classical.not_not.mp fun hm => hall ⟨m, hm⟩)
    rcases hm_ex with ⟨m, hkm⟩
    have hint_img : interior (shift k '' T.cell j) = shift k '' interior (T.cell j) := by
      rw [shift_eq_shiftHomeomorph]
      exact ((shiftHomeomorph k).image_interior (T.cell j)).symm
    rw [hint_img, Set.disjoint_left]
    rintro x hxi ⟨y, hyj, rfl⟩
    have hx_cube : shift k y ∈ interior (Set.Icc (0 : Fin d → ℝ) 1) :=
      interior_mono (cell_subset_unitCube T i) hxi
    have hy_cube : y ∈ interior (Set.Icc (0 : Fin d → ℝ) 1) :=
      interior_mono (cell_subset_unitCube T j) hyj
    obtain ⟨hx0, hx1⟩ := mem_Ioo_of_mem_interior_unitCube hx_cube m
    obtain ⟨hy0, hy1⟩ := mem_Ioo_of_mem_interior_unitCube hy_cube m
    simp only [shift, Pi.add_apply] at hx0 hx1
    have hk_gt : (-1 : ℤ) < k m := by
      exact_mod_cast (by linarith : (-1 : ℝ) < (k m : ℝ))
    have hk_lt : k m < (1 : ℤ) := by
      exact_mod_cast (by linarith : (k m : ℝ) < (1 : ℝ))
    omega

/-- Two distinct cells of a mesh meet precisely in the intersection of their frontiers. -/
theorem Mesh.cell_inter_cell_eq_frontier_inter {d : ℕ} (T : Mesh d)
    {i j : Fin T.card} (hij : i ≠ j) :
    T.cell i ∩ T.cell j = frontier (T.cell i) ∩ frontier (T.cell j) :=
  closed_convex_inter_eq_frontier_inter
    (T.isCompact_cell i).isClosed (T.isCompact_cell j).isClosed
    (T.convex_cell i) (T.convex_cell j)
    (T.interior_cell_nonempty i) (T.interior_cell_nonempty j)
    (T.interior_disjoint i j hij)

/-- Whenever `i ≠ j` or `k ≠ 0`, cell `i` and the `k`-translate of cell `j` meet precisely in
the intersection of their frontiers. -/
theorem Mesh.cell_inter_shift_cell_eq_frontier_inter {d : ℕ} (T : Mesh d)
    {i j : Fin T.card} {k : Fin d → ℤ} (h : i ≠ j ∨ k ≠ 0) :
    T.cell i ∩ (shift k '' T.cell j) =
      frontier (T.cell i) ∩ frontier (shift k '' T.cell j) := by
  have ht_cl : IsClosed (shift k '' T.cell j) := by
    rw [shift_eq_shiftHomeomorph]
    exact (shiftHomeomorph k).isClosed_image.mpr (T.isCompact_cell j).isClosed
  have ht_conv : Convex ℝ (shift k '' T.cell j) := by
    rw [Mesh.cell, simplexHull, shift_image_convexHull]
    exact convex_convexHull ℝ _
  have ht_int : (interior (shift k '' T.cell j)).Nonempty := by
    rw [shift_eq_shiftHomeomorph, ← (shiftHomeomorph k).image_interior]
    exact (T.interior_cell_nonempty j).image _
  exact closed_convex_inter_eq_frontier_inter
    (T.isCompact_cell i).isClosed ht_cl
    (T.convex_cell i) ht_conv
    (T.interior_cell_nonempty i) ht_int
    (disjoint_interior_cell_shift_cell T h)

/-! ### 5. Extreme points of simplices and conforming cell intersections -/

/-- The extreme points of a simplex with affinely independent vertices are its vertices. -/
theorem extremePoints_simplexHull {d : ℕ} {v : Fin (d + 1) → Fin d → ℝ}
    (hv : AffineIndependent ℝ v) :
    (simplexHull v).extremePoints ℝ = Set.range v := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨a, rfl⟩
  have htot : affineSpan ℝ (Set.range v) = ⊤ :=
    (hv.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  let b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) := ⟨v, hv, htot⟩
  have hb_coe : (b : Fin (d + 1) → Fin d → ℝ) = v := rfl
  have hmem : v a ∈ simplexHull v := subset_convexHull ℝ _ ⟨a, rfl⟩
  rw [mem_extremePoints]
  refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  have hnonneg : convexHull ℝ (Set.range v) = {x | ∀ m, 0 ≤ b.coord m x} := by
    simpa only [hb_coe] using b.convexHull_eq_nonneg_coord
  have hx₁_nn : ∀ m, 0 ≤ b.coord m x₁ := by
    simpa only [simplexHull, hnonneg, Set.mem_ofPred_eq] using hx₁
  have hx₂_nn : ∀ m, 0 ≤ b.coord m x₂ := by
    simpa only [simplexHull, hnonneg, Set.mem_ofPred_eq] using hx₂
  rcases hseg with ⟨c₁, c₂, hc₁, hc₂, hc, hva⟩
  have hline : c₁ • x₁ + c₂ • x₂ = AffineMap.lineMap x₁ x₂ c₂ := by
    rw [AffineMap.lineMap_apply_module, show 1 - c₂ = c₁ by linarith]
  have hzero_ne : ∀ m, m ≠ a → b.coord m x₁ = 0 ∧ b.coord m x₂ = 0 := by
    intro m hma
    have hm_va : b.coord m (v a) = 0 := by
      simpa only [hb_coe] using b.coord_apply_ne hma
    have hm_comb : b.coord m (v a) = c₁ * b.coord m x₁ + c₂ * b.coord m x₂ := by
      rw [← hva, hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      ring_nf
      have hc' : 1 - c₂ = c₁ := by linarith
      linarith [congrArg (· * b.coord m x₁) hc']
    have h1 := hx₁_nn m
    have h2 := hx₂_nn m
    exact ⟨by nlinarith, by nlinarith⟩
  have hcoord₁ : ∀ m, b.coord m x₁ = b.coord m (v a) := by
    intro m
    rcases eq_or_ne m a with rfl | hma
    · have hsum₁ : ∑ n, b.coord n x₁ = 1 := b.sum_coord_apply_eq_one x₁
      have hsum_va : ∑ n, b.coord n (v m) = 1 := b.sum_coord_apply_eq_one (v m)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hsum₁ hsum_va
      have hrest₁ : ∑ n ∈ Finset.univ.erase m, b.coord n x₁ = 0 :=
        Finset.sum_eq_zero fun n hn => (hzero_ne n (Finset.ne_of_mem_erase hn)).1
      have hrest_va : ∑ n ∈ Finset.univ.erase m, b.coord n (v m) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          simpa only [hb_coe] using b.coord_apply_ne (Finset.ne_of_mem_erase hn)
      linarith
    · rw [(hzero_ne m hma).1]
      symm
      simpa only [hb_coe] using b.coord_apply_ne hma
  have hx₁_eq : x₁ = v a := b.ext_elem hcoord₁
  have hx₂_eq : x₂ = v a := by
    have hsub : c₂ • (x₂ - v a) = 0 := by
      calc
        c₂ • (x₂ - v a) = (c₁ • x₁ + c₂ • x₂) - (c₁ + c₂) • v a := by
          rw [hx₁_eq, add_smul, smul_sub]
          abel
        _ = v a - (1 : ℝ) • v a := by rw [hva, hc]
        _ = 0 := by simp
    rcases smul_eq_zero.mp hsub with hc₂0 | hdiff
    · linarith
    · exact sub_eq_zero.mp hdiff
  exact ⟨hx₁_eq, hx₂_eq⟩

private theorem extremePoints_convexHull_subset_vertices {d : ℕ}
    {v : Fin (d + 1) → Fin d → ℝ} (hv : AffineIndependent ℝ v)
    {W : Set (Fin d → ℝ)} (hW : W ⊆ Set.range v) :
    (convexHull ℝ W).extremePoints ℝ = W := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro w hw
  have hw_ext : w ∈ (simplexHull v).extremePoints ℝ := by
    rw [extremePoints_simplexHull hv]
    exact hW hw
  rw [mem_extremePoints] at hw_ext ⊢
  refine ⟨subset_convexHull ℝ W hw, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  exact hw_ext.2 x₁ (convexHull_mono hW hx₁) x₂ (convexHull_mono hW hx₂) hseg

/-- The intersection of any cell `i` with any integer translate `shift k '' T.cell j` is the
convex hull of the vertices they share. -/
theorem Mesh.cell_inter_shift_cell_eq_convexHull {d : ℕ} (T : Mesh d)
    (i j : Fin T.card) (k : Fin d → ℤ) :
    T.cell i ∩ (shift k '' T.cell j) =
      convexHull ℝ (Set.range (T.vertex i) ∩ (shift k '' Set.range (T.vertex j))) := by
  by_cases h : i ≠ j ∨ k ≠ 0
  · obtain ⟨S₁, hS₁⟩ := T.conforming i j k h
    have h₁ : T.cell i ∩ (shift k '' T.cell j) = convexHull ℝ (T.vertex i '' S₁) := by
      rw [T.cell_inter_shift_cell_eq_frontier_inter h]
      exact hS₁
    have h' : j ≠ i ∨ -k ≠ 0 := by
      rcases h with hij | hk0
      · exact Or.inl hij.symm
      · exact Or.inr (neg_ne_zero.mpr hk0)
    obtain ⟨S₂, hS₂⟩ := T.conforming j i (-k) h'
    have h₂_pre : T.cell j ∩ (shift (-k) '' T.cell i) = convexHull ℝ (T.vertex j '' S₂) := by
      rw [T.cell_inter_shift_cell_eq_frontier_inter h']
      exact hS₂
    have h₂ : T.cell i ∩ (shift k '' T.cell j) =
        convexHull ℝ (shift k '' (T.vertex j '' S₂)) := by
      have himg := congrArg (fun A => shift k '' A) h₂_pre
      rw [Set.image_inter (shift_injective k), shift_image_convexHull] at himg
      have hback : shift k '' (shift (-k) '' T.cell i) = T.cell i := by
        ext x
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simpa only [shift_neg_shift] using hz
        · intro hx
          exact ⟨shift (-k) x, ⟨x, hx, rfl⟩, shift_neg_shift k x⟩
      rw [hback, Set.inter_comm] at himg
      exact himg
    let W₁ : Set (Fin d → ℝ) := T.vertex i '' S₁
    let W₂ : Set (Fin d → ℝ) := shift k '' (T.vertex j '' S₂)
    have hW₁_sub : W₁ ⊆ Set.range (T.vertex i) := Set.image_subset_range _ _
    let v₂ : Fin (d + 1) → Fin d → ℝ := fun a => shift k (T.vertex j a)
    have hv₂_ind : AffineIndependent ℝ v₂ := by
      have hv₂_eq : v₂ = (shiftAffineEquiv k).toAffineMap ∘ T.vertex j := by
        ext a m
        exact congr_fun (congr_fun (shift_eq_shiftAffineEquiv k) (T.vertex j a)) m
      rw [hv₂_eq]
      exact (T.affineIndependent j).map' (shiftAffineEquiv k).toAffineMap
        (shiftAffineEquiv k).injective
    have hv₂_range : Set.range v₂ = shift k '' Set.range (T.vertex j) := by
      ext x
      simp [v₂]
    have hW₂_sub : W₂ ⊆ Set.range v₂ := by
      rw [hv₂_range]
      exact Set.image_mono (Set.image_subset_range _ _)
    have hext₁ : (T.cell i ∩ (shift k '' T.cell j)).extremePoints ℝ = W₁ := by
      rw [h₁]
      exact extremePoints_convexHull_subset_vertices (T.affineIndependent i) hW₁_sub
    have hext₂ : (T.cell i ∩ (shift k '' T.cell j)).extremePoints ℝ = W₂ := by
      rw [h₂]
      exact extremePoints_convexHull_subset_vertices hv₂_ind hW₂_sub
    have hW_eq : W₁ = Set.range (T.vertex i) ∩ (shift k '' Set.range (T.vertex j)) := by
      apply Set.Subset.antisymm
      · refine Set.subset_inter hW₁_sub ?_
        rw [hext₁.symm.trans hext₂, ← hv₂_range]
        exact hW₂_sub
      · intro p ⟨hp₁, hp₂⟩
        have hp_inter : p ∈ T.cell i ∩ (shift k '' T.cell j) := by
          refine ⟨subset_convexHull ℝ _ hp₁, ?_⟩
          rw [Mesh.cell, simplexHull, shift_image_convexHull]
          exact subset_convexHull ℝ _ hp₂
        have hp_ext_i : p ∈ (T.cell i).extremePoints ℝ := by
          rw [Mesh.cell, extremePoints_simplexHull (T.affineIndependent i)]
          exact hp₁
        rw [← hext₁, mem_extremePoints]
        rw [mem_extremePoints] at hp_ext_i
        exact ⟨hp_inter, fun x₁ hx₁ x₂ hx₂ hseg => hp_ext_i.2 x₁ hx₁.1 x₂ hx₂.1 hseg⟩
    rw [h₁, ← hW_eq]
  · have h_eq : i = j ∧ k = 0 :=
      ⟨Classical.not_not.mp fun hij => h (Or.inl hij),
       Classical.not_not.mp fun hk0 => h (Or.inr hk0)⟩
    rcases h_eq with ⟨rfl, rfl⟩
    simp [Mesh.cell, simplexHull]

/-- The intersection of any two cells of a mesh is the convex hull of the vertices they share. -/
theorem Mesh.cell_inter_cell_eq_convexHull {d : ℕ} (T : Mesh d)
    (i j : Fin T.card) :
    T.cell i ∩ T.cell j =
      convexHull ℝ (Set.range (T.vertex i) ∩ Set.range (T.vertex j)) := by
  simpa only [shift_image_zero] using T.cell_inter_shift_cell_eq_convexHull i j 0

/-! ### 6. Euclidean cell diameter and mesh size bounds -/

/-- Any two points of cell `i` are at Euclidean distance at most `T.diam i`. -/
theorem Mesh.euclideanNorm_sub_le_diam {d : ℕ} (T : Mesh d) (i : Fin T.card)
    {x y : Fin d → ℝ} (hx : x ∈ T.cell i) (hy : y ∈ T.cell i) :
    euclideanNorm (x - y) ≤ T.diam i := by
  have hbdd : BddAbove (Set.range fun ab : Fin (d + 1) × Fin (d + 1) =>
      euclideanNorm (T.vertex i ab.1 - T.vertex i ab.2)) :=
    (Set.finite_range _).bddAbove
  have hvert : ∀ a : Fin (d + 1), euclideanNorm (y - T.vertex i a) ≤ T.diam i := by
    intro a
    have ha_sub : T.cell i ⊆ {z : Fin d → ℝ | euclideanNorm (z - T.vertex i a) ≤ T.diam i} := by
      refine convexHull_min ?_ (convex_closedBall_euclideanNorm (T.vertex i a) (T.diam i))
      rintro _ ⟨b, rfl⟩
      exact le_ciSup hbdd (b, a)
    exact ha_sub hy
  have hy_sub : T.cell i ⊆ {z : Fin d → ℝ | euclideanNorm (z - y) ≤ T.diam i} := by
    refine convexHull_min ?_ (convex_closedBall_euclideanNorm y (T.diam i))
    rintro _ ⟨a, rfl⟩
    change euclideanNorm (T.vertex i a - y) ≤ T.diam i
    rw [euclideanNorm_sub_comm]
    exact hvert a
  exact hy_sub hx

/-- Every cell diameter is bounded above by the global mesh size. -/
theorem Mesh.diam_le_size {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    T.diam i ≤ T.size :=
  le_ciSup (Set.finite_range T.diam).bddAbove i

/-! ### 7. Cardinality and positivity of mesh size across dimensions -/

/-- Every mesh (in any dimension `d ≥ 0`) has at least one cell. -/
theorem Mesh.one_le_card {d : ℕ} (T : Mesh d) :
    1 ≤ T.card := by
  have h0 : (0 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
    ⟨le_rfl, fun _ => zero_le_one⟩
  rw [← T.cover] at h0
  rcases Set.mem_iUnion.mp h0 with ⟨i, _⟩
  exact Nat.succ_le_of_lt i.pos

/-- In dimension `d ≥ 1`, the global mesh size is strictly positive. -/
theorem Mesh.size_pos {d : ℕ} (T : Mesh d) (hd : 1 ≤ d) :
    0 < T.size := by
  have hcard : 0 < T.card := T.one_le_card
  let i₀ : Fin T.card := ⟨0, hcard⟩
  let a₀ : Fin (d + 1) := ⟨0, by omega⟩
  let a₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hne_idx : a₀ ≠ a₁ := by
    intro h
    have hv : a₀.val = a₁.val := congrArg Fin.val h
    dsimp [a₀, a₁] at hv
    omega
  have hne_pt : T.vertex i₀ a₀ ≠ T.vertex i₀ a₁ := fun h =>
    hne_idx ((T.affineIndependent i₀).injective h)
  have hpos_dist : 0 < euclideanNorm (T.vertex i₀ a₀ - T.vertex i₀ a₁) :=
    euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr hne_pt)
  have hbdd : BddAbove (Set.range fun ab : Fin (d + 1) × Fin (d + 1) =>
      euclideanNorm (T.vertex i₀ ab.1 - T.vertex i₀ ab.2)) :=
    (Set.finite_range _).bddAbove
  have hpos_diam : 0 < T.diam i₀ :=
    lt_of_lt_of_le hpos_dist (le_ciSup hbdd (a₀, a₁))
  exact lt_of_lt_of_le hpos_diam (T.diam_le_size i₀)

/-- In dimension `d = 0`, every mesh has exactly one cell. -/
theorem Mesh.card_eq_one_of_zero (T : Mesh 0) :
    T.card = 1 := by
  have hle : 1 ≤ T.card := T.one_le_card
  by_contra hne
  have hgt : 2 ≤ T.card := by omega
  let i₀ : Fin T.card := ⟨0, by omega⟩
  let i₁ : Fin T.card := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    dsimp [i₀, i₁] at hv
    omega
  obtain ⟨x, hx⟩ := T.interior_cell_nonempty i₀
  obtain ⟨y, hy⟩ := T.interior_cell_nonempty i₁
  have hxy : x = y := Subsingleton.elim x y
  exact Set.disjoint_left.mp (T.interior_disjoint i₀ i₁ hij) hx (hxy ▸ hy)

/-- In dimension `d = 0`, the global mesh size is zero. -/
theorem Mesh.size_eq_zero_of_zero (T : Mesh 0) :
    T.size = 0 := by
  have hcard : 0 < T.card := T.one_le_card
  have : Nonempty (Fin T.card) := ⟨⟨0, hcard⟩⟩
  have hdiam_zero : ∀ i : Fin T.card, T.diam i = 0 := by
    intro i
    change (⨆ ab : Fin 1 × Fin 1, euclideanNorm (T.vertex i ab.1 - T.vertex i ab.2)) = 0
    have hterm : ∀ ab : Fin 1 × Fin 1,
        euclideanNorm (T.vertex i ab.1 - T.vertex i ab.2) = 0 := by
      intro ab
      have h0 : T.vertex i ab.1 - T.vertex i ab.2 = 0 := Subsingleton.elim _ _
      rw [h0]
      exact euclideanNorm_zero 0
    simp only [hterm, ciSup_const]
  simp only [Mesh.size, hdiam_zero, ciSup_const]

private theorem nonempty_mesh_zero : Nonempty (Mesh 0) := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨{
    card := 1
    vertex := fun _ _ => 0
    affineIndependent := fun _ => affineIndependent_of_subsingleton ℝ _
    cover := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      simp [simplexHull]
    interior_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
    conforming := fun i j k h => by
      rcases h with hij | hk
      · exact absurd (Subsingleton.elim i j) hij
      · exact absurd (Subsingleton.elim k 0) hk
  }⟩

end

end NumericsBase.FiniteElements
