# Report: FE-MESH-GEOMETRY-CONTRACT

## Summary

Added the 30 vault notes (8 definitions from `NumericsBase.FiniteElements.Mesh` and 22 theorems from `NumericsBase.FiniteElements.MeshGeometry`) and the partial standalone challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` for the unblocked Mathlib-only theorem.

## Files Created

### Definition Notes (`NumericsBase.FiniteElements.Mesh`, no `challenge` field)
- `vault/NumericsBase/FiniteElements/Coordinate-Euclidean-Norm.md` — `euclideanNorm`
- `vault/NumericsBase/FiniteElements/Simplex-Hull.md` — `simplexHull`
- `vault/NumericsBase/FiniteElements/Integer-Lattice-Shift.md` — `shift`
- `vault/NumericsBase/FiniteElements/Periodic-Simplicial-Mesh.md` — `Mesh`
- `vault/NumericsBase/FiniteElements/Mesh-Cell.md` — `Mesh.cell`
- `vault/NumericsBase/FiniteElements/Mesh-Cell-Diameter.md` — `Mesh.diam`
- `vault/NumericsBase/FiniteElements/Mesh-Size.md` — `Mesh.size`
- `vault/NumericsBase/FiniteElements/Mesh-Shape-Regularity.md` — `Mesh.IsShapeRegular`

### Theorem Notes (`NumericsBase.FiniteElements.MeshGeometry`)
- **Unblocked (with `challenge: "Challenges.NumericsBase.FiniteElements.MeshGeometry"`):**
  - `vault/NumericsBase/FiniteElements/Unit-Cube-Half-Open-Closed-Measure.md` — `volume_restrict_unitCube_Ico_eq_Icc`
- **Blocked from challenge (no `challenge` field):**
  - `Mesh-Cell-Compact.md` (`Mesh.isCompact_cell`), `Mesh-Cell-Convex.md` (`Mesh.convex_cell`), `Mesh-Cell-Measurable.md` (`Mesh.measurableSet_cell`), `Mesh-Cell-Interior-Nonempty.md` (`Mesh.interior_cell_nonempty`), `Mesh-Cell-Volume-Pos.md` (`Mesh.volume_cell_pos`), `Mesh-Cell-Volume-Finite.md` (`Mesh.volume_cell_lt_top`), `Mesh-Cell-Frontier-Null.md` (`Mesh.volume_frontier_cell`), `Mesh-AE-Unique-Cell-Interior.md` (`Mesh.ae_existsUnique_mem_interior_cell`), `Mesh-Cube-LIntegral-Sum-Cells.md` (`Mesh.setLIntegral_Icc_eq_sum_cell`), `Mesh-Cube-Integral-Sum-Cells.md` (`Mesh.setIntegral_Icc_eq_sum_cell`), `Mesh-Distinct-Cells-Frontier-Intersection.md` (`Mesh.cell_inter_cell_eq_frontier_inter`), `Mesh-Translated-Cells-Frontier-Intersection.md` (`Mesh.cell_inter_shift_cell_eq_frontier_inter`), `Simplex-Extreme-Points.md` (`extremePoints_simplexHull`), `Mesh-Translated-Cell-Intersection-Convex-Hull.md` (`Mesh.cell_inter_shift_cell_eq_convexHull`), `Mesh-Cell-Intersection-Convex-Hull.md` (`Mesh.cell_inter_cell_eq_convexHull`), `Mesh-Cell-Distance-Le-Diam.md` (`Mesh.euclideanNorm_sub_le_diam`), `Mesh-Cell-Diam-Le-Size.md` (`Mesh.diam_le_size`), `Mesh-One-Le-Card.md` (`Mesh.one_le_card`), `Mesh-Size-Pos.md` (`Mesh.size_pos`), `Mesh-Zero-Dim-Card.md` (`Mesh.card_eq_one_of_zero`), `Mesh-Zero-Dim-Size.md` (`Mesh.size_eq_zero_of_zero`).

### Challenge Files
- `Challenges/NumericsBase/FiniteElements/MeshGeometry.lean` — standalone Mathlib challenge for `volume_restrict_unitCube_Ico_eq_Icc`
- `Challenges/NumericsBase/FiniteElements/MeshGeometry.json` — manifest targeting `NumericsBase.FiniteElements.MeshGeometry`

## Omissions, Blocked Definitions, and Bibliography Notes

- **Omitted spurious note name:** `Almost-Everywhere.md` matches no declaration in `Mesh.lean` or `MeshGeometry.lean` (it was parsed from the section heading "Almost-Everywhere Cell Interiors, …" in the proposal).
- **Omitted challenge module:** `Challenges/NumericsBase/FiniteElements/Mesh.{lean,json}` was not created because `lean/NumericsBase/FiniteElements/Mesh.lean` contains only definitions and no theorems.
- **Definitions blocking challenges (outside `Spec/` and `Interface/`):** All 21 remaining theorems in `MeshGeometry.lean` depend on definitions in `NumericsBase.FiniteElements.Mesh` (`Mesh`, `Mesh.cell`, `Mesh.diam`, `Mesh.size`, `euclideanNorm`, `shift`, `simplexHull`). Once these definitions are approved and promoted to `Spec/`, all 21 theorems can be added to `Challenges.NumericsBase.FiniteElements.MeshGeometry`.
- **Bibliography key:** `ernFiniteElementsApproximation2021` currently lives in `bibliography/proposed.bib` rather than the canonical `bibliography/mfgv10_nn.bib`, so `sources` was left as `[]` on all notes.

## Checks

- `lake build Challenges.NumericsBase.FiniteElements.MeshGeometry` succeeded cleanly (only expected `sorry` and `Mathlib` module-system warnings).

## Fidelity and Vacuity Notes

- No theorems are vacuous or weaker than advertised.
- Note on `Mesh.IsShapeRegular`: when `δ = 0`, Lean's `T.diam i / 0 = 0` degenerates the inscribed-ball radius to `0`, so downstream theorems using `IsShapeRegular` should always require `0 < δ`.
