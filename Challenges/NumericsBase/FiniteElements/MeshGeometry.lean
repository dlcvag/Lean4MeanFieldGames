/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.FiniteElements.Mesh

/-!
# Challenge: Geometry and measure decomposition of periodic simplicial meshes

Targets from `NumericsBase.FiniteElements.MeshGeometry`: the basic properties of cells and meshes,
the decomposition of the unit cube and its integrals into cells, the conformity of cells and their
integer translates, and the extreme points of a simplex.
-/

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace NumericsBase.FiniteElements

noncomputable section

/-- Each cell of a mesh is compact. -/
theorem Mesh.isCompact_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    IsCompact (T.cell i) := by
  sorry

/-- Each cell of a mesh is convex. -/
theorem Mesh.convex_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    Convex ℝ (T.cell i) := by
  sorry

/-- Each cell of a mesh is Borel measurable. -/
theorem Mesh.measurableSet_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    MeasurableSet (T.cell i) := by
  sorry

/-- Each cell of a mesh has nonempty interior. -/
theorem Mesh.interior_cell_nonempty {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    (interior (T.cell i)).Nonempty := by
  sorry

/-- Each cell of a mesh has strictly positive Lebesgue volume. -/
theorem Mesh.volume_cell_pos {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    0 < volume (T.cell i) := by
  sorry

/-- Each cell of a mesh has finite Lebesgue volume. -/
theorem Mesh.volume_cell_lt_top {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    volume (T.cell i) < ⊤ := by
  sorry

/-- The frontier of each cell of a mesh has Lebesgue measure zero. -/
theorem Mesh.volume_frontier_cell {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    volume (frontier (T.cell i)) = 0 := by
  sorry

/-- Almost every point of the closed unit cube lies in the interior of a unique cell. -/
theorem Mesh.ae_existsUnique_mem_interior_cell {d : ℕ} (T : Mesh d) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0 : Fin d → ℝ) 1),
      ∃! i : Fin T.card, x ∈ interior (T.cell i) := by
  sorry

/-- The Lebesgue integral of any nonnegative extended-real function over the closed unit cube
equals the sum over all cells of its Lebesgue integrals over the cells. -/
theorem Mesh.setLIntegral_Icc_eq_sum_cell {d : ℕ} (T : Mesh d)
    (f : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ x in Set.Icc (0 : Fin d → ℝ) 1, f x) =
      ∑ i : Fin T.card, ∫⁻ x in T.cell i, f x := by
  sorry

/-- For any function integrable on the closed unit cube into a real normed space, the Bochner
integral over `[0, 1]^d` equals the sum over all cells of the cell integrals. -/
theorem Mesh.setIntegral_Icc_eq_sum_cell {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Mesh d)
    {f : (Fin d → ℝ) → E} (hf : IntegrableOn f (Set.Icc (0 : Fin d → ℝ) 1) volume) :
    (∫ x in Set.Icc (0 : Fin d → ℝ) 1, f x) =
      ∑ i : Fin T.card, ∫ x in T.cell i, f x := by
  sorry

/-- Restricted Lebesgue measure on the half-open unit cube `[0, 1)^d` equals restricted Lebesgue
measure on the closed unit cube `[0, 1]^d`. Consequently, Bochner integrals, Lebesgue integrals,
`IntegrableOn`, `MemLp`, and almost-everywhere predicates over `[0, 1)^d` and `[0, 1]^d` agree. -/
theorem volume_restrict_unitCube_Ico_eq_Icc (d : ℕ) :
    volume.restrict (Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1) =
      volume.restrict (Set.Icc (0 : Fin d → ℝ) 1) := by
  sorry

/-- Two distinct cells of a mesh meet precisely in the intersection of their frontiers. -/
theorem Mesh.cell_inter_cell_eq_frontier_inter {d : ℕ} (T : Mesh d)
    {i j : Fin T.card} (hij : i ≠ j) :
    T.cell i ∩ T.cell j = frontier (T.cell i) ∩ frontier (T.cell j) := by
  sorry

/-- Whenever `i ≠ j` or `k ≠ 0`, cell `i` and the `k`-translate of cell `j` meet precisely in
the intersection of their frontiers. -/
theorem Mesh.cell_inter_shift_cell_eq_frontier_inter {d : ℕ} (T : Mesh d)
    {i j : Fin T.card} {k : Fin d → ℤ} (h : i ≠ j ∨ k ≠ 0) :
    T.cell i ∩ (shift k '' T.cell j) =
      frontier (T.cell i) ∩ frontier (shift k '' T.cell j) := by
  sorry

/-- The extreme points of a simplex with affinely independent vertices are its vertices. -/
theorem extremePoints_simplexHull {d : ℕ} {v : Fin (d + 1) → Fin d → ℝ}
    (hv : AffineIndependent ℝ v) :
    (simplexHull v).extremePoints ℝ = Set.range v := by
  sorry

/-- The intersection of any cell `i` with any integer translate `shift k '' T.cell j` is the
convex hull of the vertices they share. -/
theorem Mesh.cell_inter_shift_cell_eq_convexHull {d : ℕ} (T : Mesh d)
    (i j : Fin T.card) (k : Fin d → ℤ) :
    T.cell i ∩ (shift k '' T.cell j) =
      convexHull ℝ (Set.range (T.vertex i) ∩ (shift k '' Set.range (T.vertex j))) := by
  sorry

/-- The intersection of any two cells of a mesh is the convex hull of the vertices they share. -/
theorem Mesh.cell_inter_cell_eq_convexHull {d : ℕ} (T : Mesh d)
    (i j : Fin T.card) :
    T.cell i ∩ T.cell j =
      convexHull ℝ (Set.range (T.vertex i) ∩ Set.range (T.vertex j)) := by
  sorry

/-- Any two points of cell `i` are at Euclidean distance at most `T.diam i`. -/
theorem Mesh.euclideanNorm_sub_le_diam {d : ℕ} (T : Mesh d) (i : Fin T.card)
    {x y : Fin d → ℝ} (hx : x ∈ T.cell i) (hy : y ∈ T.cell i) :
    euclideanNorm (x - y) ≤ T.diam i := by
  sorry

/-- Every cell diameter is bounded above by the global mesh size. -/
theorem Mesh.diam_le_size {d : ℕ} (T : Mesh d) (i : Fin T.card) :
    T.diam i ≤ T.size := by
  sorry

/-- Every mesh (in any dimension `d ≥ 0`) has at least one cell. -/
theorem Mesh.one_le_card {d : ℕ} (T : Mesh d) :
    1 ≤ T.card := by
  sorry

/-- In dimension `d ≥ 1`, the global mesh size is strictly positive. -/
theorem Mesh.size_pos {d : ℕ} (T : Mesh d) (hd : 1 ≤ d) :
    0 < T.size := by
  sorry

/-- In dimension `d = 0`, every mesh has exactly one cell. -/
theorem Mesh.card_eq_one_of_zero (T : Mesh 0) :
    T.card = 1 := by
  sorry

/-- In dimension `d = 0`, the global mesh size is zero. -/
theorem Mesh.size_eq_zero_of_zero (T : Mesh 0) :
    T.size = 0 := by
  sorry

end

end NumericsBase.FiniteElements
