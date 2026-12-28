# Report: FE-MESH-GEOMETRY

## Summary

All requested definitions (8 declarations in `lean/NumericsBase/FiniteElements/Mesh.lean`) and all
seven result groups (22 theorems in `lean/NumericsBase/FiniteElements/MeshGeometry.lean`) have been
stated, documented in `docs/proposals/FE-MESH-GEOMETRY.md`, and proved in full without `sorry`,
custom axioms, or metaprogramming.

Verification checks completed on branch `work/FE-MESH-GEOMETRY`:
- `lake build NumericsBase.FiniteElements.Mesh NumericsBase.FiniteElements.MeshGeometry check_axioms`
  passed with zero errors and zero linter warnings.
- `lake exe check_axioms NumericsBase.FiniteElements.Mesh` passed (`OK (28 declarations)`).
- `lake exe check_axioms NumericsBase.FiniteElements.MeshGeometry` passed (`OK (92 declarations)`).
- `python3 tools/mfg.py check` passed (`check_replay: OK (4375 declarations in 164 modules)`,
  `check_axioms: OK (4375 declarations)`, `coherence: 310 notes, 0 problems`).

## What Was Stated and Proved

### Definitions (`lean/NumericsBase/FiniteElements/Mesh.lean`, namespace `NumericsBase.FiniteElements`)

Written on `Fin d → ℝ` with unit cube `Set.Icc (0 : Fin d → ℝ) 1`, importing `Mathlib` only:
- `euclideanNorm`: `Real.sqrt (dotProduct p p)`.
- `simplexHull`, `shift`, `Mesh` (`card`, `vertex`, `affineIndependent`, `cover`,
  `interior_disjoint`, `conforming`), `Mesh.cell`, `Mesh.diam`, `Mesh.size`, `Mesh.IsShapeRegular`.

### Results (`lean/NumericsBase/FiniteElements/MeshGeometry.lean`, namespace `NumericsBase.FiniteElements`)

1. **Cell geometry and measure (Item 1):**
   - `Mesh.isCompact_cell`, `Mesh.convex_cell`, `Mesh.measurableSet_cell`,
     `Mesh.interior_cell_nonempty`, `Mesh.volume_cell_pos`, `Mesh.volume_cell_lt_top` (for all
     `d : ℕ`).
2. **Null cell frontiers (Item 2):**
   - `Mesh.volume_frontier_cell`: `volume (frontier (T.cell i)) = 0`.
3. **Almost-everywhere unique cell interior, integral sums, and cube agreement (Item 3):**
   - `Mesh.ae_existsUnique_mem_interior_cell`: `∀ᵐ x ∂volume.restrict (Set.Icc 0 1), ∃! i, x ∈ interior (T.cell i)`.
   - `Mesh.setLIntegral_Icc_eq_sum_cell`: `∫⁻ x in Set.Icc 0 1, f x = ∑ i, ∫⁻ x in T.cell i, f x`
     (proved via equality of restricted measures, so no measurability hypothesis on `f` is needed).
   - `Mesh.setIntegral_Icc_eq_sum_cell`: for `f : (Fin d → ℝ) → E` into any real normed vector
     space `E` with `IntegrableOn f (Set.Icc 0 1) volume`,
     `∫ x in Set.Icc 0 1, f x = ∑ i, ∫ x in T.cell i, f x`.
   - `volume_restrict_unitCube_Ico_eq_Icc`:
     `volume.restrict (Set.pi Set.univ fun _ => Set.Ico 0 1) = volume.restrict (Set.Icc 0 1)`,
     establishing agreement of Bochner integrals, Lebesgue integrals, `IntegrableOn`, `MemLp`, and
     almost-everywhere predicates between the papers' half-open cube `[0, 1)^d` and `[0, 1]^d`.
4. **Frontier intersections (Item 4):**
   - `Mesh.cell_inter_cell_eq_frontier_inter` (`i ≠ j`) and
     `Mesh.cell_inter_shift_cell_eq_frontier_inter` (`i ≠ j ∨ k ≠ 0`), stated in the sharp equality
     form `K₁ ∩ K₂ = frontier K₁ ∩ frontier K₂` since cells and their translates are closed.
5. **Simplex extreme points and conforming intersections (Item 5):**
   - `extremePoints_simplexHull`: `(simplexHull v).extremePoints ℝ = Set.range v` for affinely
     independent `v : Fin (d + 1) → Fin d → ℝ`.
   - `Mesh.cell_inter_shift_cell_eq_convexHull` and `Mesh.cell_inter_cell_eq_convexHull`: for all
     `i, j : Fin T.card` and `k : Fin d → ℤ` (without needing `i ≠ j ∨ k ≠ 0`), the intersection is
     the convex hull of the shared vertices. Combining `T.conforming i j k` with
     `T.conforming j i (-k)` and `extremePoints_simplexHull` determines the vertex subset uniquely,
     confirming that `Mesh.conforming` as written in the challenge is mathematically sufficient.
6. **Euclidean cell diameter and mesh size bounds (Item 6):**
   - `Mesh.euclideanNorm_sub_le_diam` and `Mesh.diam_le_size`.
7. **Cardinality and mesh size across dimensions (Item 7):**
   - `Mesh.one_le_card` holds in every dimension `d ≥ 0` (since `0 ∈ Set.Icc 0 1`).
   - `Mesh.size_pos` holds for `1 ≤ d`.
   - For `d = 0`, `Mesh 0` is inhabited (verified privately by `nonempty_mesh_zero`), and every
     `T : Mesh 0` satisfies `Mesh.card_eq_one_of_zero` (`T.card = 1`) and
     `Mesh.size_eq_zero_of_zero` (`T.size = 0`).

## What Mathlib and the Library Already Had

- **Mathlib:**
  - `Set.Finite.isCompact_convexHull`, `convex_convexHull`, `IsCompact.measurableSet`,
    `IsCompact.measure_lt_top`, `IsOpen.measure_pos`.
  - `interior_convexHull_nonempty_iff_affineSpan_eq_top` and
    `AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one` (giving nonempty interior in
    two lines).
  - `Convex.addHaar_frontier` (giving null frontier of convex sets directly).
  - `Convex.closure_interior_eq_closure_of_nonempty_interior` (used to show disjoint interiors of
    closed convex sets with nonempty interior force intersection inside both frontiers).
  - `extremePoints_convexHull_subset`, `AffineBasis.convexHull_eq_nonneg_coord`,
    `AffineBasis.sum_coord_apply_eq_one`, and `AffineBasis.ext_elem` (used to prove
    `extremePoints_simplexHull`; note that `AffineIndependent.convexIndependent` is still a TODO in
    `Mathlib.Analysis.Convex.Independent`).
  - `Measure.ae_eq_set_pi` and `Ico_ae_eq_Icc` (used for `volume_restrict_unitCube_Ico_eq_Icc`).
  - `PiLp.norm_eq_of_L2` and `convex_closedBall` on `EuclideanSpace ℝ (Fin d)` (bridged privately
    to `euclideanNorm`).
- **Library (`AnalysisBase.Domains`):**
  - `CubeTorus.lean` and `TorusModel.lean` had private measure-equivalence lemmas between `[0, 1)^d`
    and `(0, 1]^d`, not a public theorem equating `volume.restrict` on `[0, 1)^d` and `[0, 1]^d`,
    and importing `AnalysisBase.Domains` was unnecessary here since the 8-line proof uses Mathlib
    directly.

## What Is Left / Open Questions

- **Nothing from Items 1–7 is unproved or omitted.**
- **Literature page numbers:** Because `literature/` is gitignored and absent in this delegated
  clone, `Mesh.lean` and `docs/proposals/FE-MESH-GEOMETRY.md` cite Chapters 7, 8, and 11 of Ern and
  Guermond (2021) without printed page numbers; exact printed page numbers from
  `literature/books/foundations/ErnGuermond2021.pdf` should be supplied when creating the vault
  notes.
- **Granularity of vault notes:** `docs/proposals/FE-MESH-GEOMETRY.md` proposes individual note
  names for each declaration, though the owner may prefer grouping the six basic cell properties of
  Item 1 (or the `d = 0` companions of Item 7) into combined notes when installing challenges and
  vault notes.
