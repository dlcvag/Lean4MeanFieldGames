# Fidelity comparison: Mesh-Translated-Cell-Intersection-Convex-Hull

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: an unpublished manuscript, “Meshes and finite element spaces”, lines 896–910. Fix a spatial dimension d and a periodic conforming simplicial mesh of the unit cube. Every cell is a closed, full-dimensional simplex; the cells cover the torus, interiors are disjoint, and opposite faces match. For every cell K, h_K is its Euclidean diameter and rho_K its largest inscribed-ball radius. A family is delta-shape-regular when a single delta > 1, independent of the family index, bounds h_K/rho_K for every cell of every mesh. For a finite mesh, h is the maximum of h_K. Conformity means intersections are common faces, including across lattice translates. Nestedness and h_k -> 0 are assumptions on a sequence, not on one mesh or on the geometric common-face identity. These notes have empty source metadata; this passage supplies the relevant mathematical benchmark rather than an invented bibliography entry.

## Comparison and verdict

Verdict: PASS

The source common-face geometry, the note's displayed equality, and `Mesh.cell_inter_shift_cell_eq_convexHull` in `lean/NumericsBase/FiniteElements/MeshGeometry.lean:450` agree. The claim is for every translate, not only adjacent or distinct cells. Ern–Guermond Chapter 8, Definition 8.11 and the paragraph after Proposition 8.12 (printed p.94), confirm the common-face/common-vertex characterization for matching meshes. The periodic version is explicitly supplied by the paper's opposite-face matching convention and the project's `conforming` field.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Spatial dimension; d=0 is a harmless degenerate extension, checked below. |
| T : Mesh d | source | One finite conforming periodic simplicial mesh, as in the paper. |
| T.card : ℕ | source | Finite number of cells. |
| T.vertex | source | For each cell index, d+1 vertices in coordinate space. |
| T.affineIndependent | source | Every cell is a full-dimensional nondegenerate simplex. |
| T.cover | source | The closed cells cover the closed unit cube exactly. |
| T.interior_disjoint | source | Different cells have disjoint interiors. |
| T.conforming | source | For every i,j and integer k with i≠j or k≠0, a vertex subset S spans the frontier intersection; periodic conformity in the paper. The symmetric condition follows by swapping i,j and using -k. |
| i : Fin T.card | source | First arbitrary cell. |
| j : Fin T.card | source | Second arbitrary cell, possibly i. |
| k : Fin d → ℤ | source | Arbitrary integer lattice translation from periodicity. |

Proof sketch independently checking the geometry: cube containment makes interiors disjoint across nonzero integer shifts; for zero shift this is the mesh field. Closed convex full-dimensional cells with disjoint interiors intersect on their frontiers. Conformity therefore expresses the intersection as a face of each simplex, using -k for the second. The extreme points of a simplex face are exactly its selected vertices; equality of the two faces identifies the common extreme points. Conversely every common vertex belongs to the intersection, so their convex hull is the entire intersection. If i=j and k=0, both sides are the cell. Empty intersections give convexHull(empty)=empty. The d=0 case reduces to the single cell and zero shift.

The conclusion contains no numerical constant or existential witness. The face subset appearing in the Mesh field is allowed to depend on i,j,k; it is not a preselected universal subset. This is a useful exact geometry lemma, not a surrogate for a finite-element convergence theorem. Definitions in the closure mean literal translations and convex hulls. The note's sentence saying the definitions are outside Spec is outdated (they now are in Spec); this does not change the mathematical statement, and no challenge is claimed for this audit.

The project-defined closure was opened: `euclideanNorm`, `simplexHull`, `shift`, all six fields of `Mesh`, `Mesh.cell`, and `Mesh.diam` in `lean/NumericsBase/Spec/FiniteElements/Mesh.lean`. There is no hidden shape-regularity or refinement assumption in `Mesh`. The coordinate norm is explicitly sqrt(sum x_i²), not the default sup norm. A finite simplex has diameter equal to the largest vertex distance: express two points as convex combinations, apply the triangle inequality to the double convex combination of vertex differences, and obtain the bound by the maximum vertex distance; the reverse inequality follows because vertices belong to the simplex. The two finite suprema are genuine maxima, not conditionally-complete-order junk values. The vertex-pair index set is nonempty even when d=0. `cover` implies the cell index set is nonempty because the cube contains 0.

A concrete nonvacuity witness is d=1, one cell with vertices 0 and 1. Its integer translates meet only at an endpoint or coincide; all Mesh fields hold. For d=0 the ambient space has one point and a valid mesh has one cell, diameter and size zero. No integration, duality, weak compactness or support trap applies. All hypotheses have standard geometric meanings.

Mechanical check: `python3 tools/mfg.py coherence` completed with no warning for this declaration and no nullary-Prop warning. It exited 1 only because `docs/ledger.csv` is stale; five open-task warnings concerned other notes, and 388 missing upstream-note links were reported globally. No generated file was refreshed. This is a statement audit, not a new build or kernel-replay receipt.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.
