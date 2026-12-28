# Fidelity comparison: Mesh-Size

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: an unpublished manuscript, “Meshes and finite element spaces”, lines 896–910. Fix a spatial dimension d and a periodic conforming simplicial mesh of the unit cube. Every cell is a closed, full-dimensional simplex; the cells cover the torus, interiors are disjoint, and opposite faces match. For every cell K, h_K is its Euclidean diameter and rho_K its largest inscribed-ball radius. A family is delta-shape-regular when a single delta > 1, independent of the family index, bounds h_K/rho_K for every cell of every mesh. For a finite mesh, h is the maximum of h_K. Conformity means intersections are common faces, including across lattice translates. Nestedness and h_k -> 0 are assumptions on a sequence, not on one mesh or on the geometric common-face identity. These notes have empty source metadata; this passage supplies the relevant mathematical benchmark rather than an invented bibliography entry.

## Comparison and verdict

Verdict: PASS

The body's finite supremum is exactly the maximum mesh diameter in the source and the note. The additional book citation is verified more precisely at Ern–Guermond, Chapter 8 section 8.2, printed p.92, immediately after Definition 8.4, rather than Chapter 11 alone. The book explicitly calls max_K diam(K) the meshsize. The periodic/simplicial restriction is the stated object of this project definition, also present in the paper reconstruction.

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
| i : Fin T.card (supremum index) | source | All cells of the given mesh. |
| ab : Fin (d+1) × Fin (d+1) (diameter index) | typing | Finite encoding of all ordered vertex pairs, each pair separately quantified. |

Definition sub-verdicts: body PASS; carrier/type PASS (a finite real maximum); representative independence PASS (reindexing either vertices or cells leaves the maximum unchanged); characterization PASS (the convex-combination proof below identifies actual Euclidean diameter); arbitrary-choice/junk PASS (no choice operator or empty/unbounded supremum is used on a valid mesh). Size depends only on T and its Euclidean geometry. In dimension one the one-cell witness has size 1. No uniform-in-family claim or hidden convergence rate is asserted.

The project-defined closure was opened: `euclideanNorm`, `simplexHull`, `shift`, all six fields of `Mesh`, `Mesh.cell`, and `Mesh.diam` in `lean/NumericsBase/Spec/FiniteElements/Mesh.lean`. There is no hidden shape-regularity or refinement assumption in `Mesh`. The coordinate norm is explicitly sqrt(sum x_i²), not the default sup norm. A finite simplex has diameter equal to the largest vertex distance: express two points as convex combinations, apply the triangle inequality to the double convex combination of vertex differences, and obtain the bound by the maximum vertex distance; the reverse inequality follows because vertices belong to the simplex. The two finite suprema are genuine maxima, not conditionally-complete-order junk values. The vertex-pair index set is nonempty even when d=0. `cover` implies the cell index set is nonempty because the cube contains 0.

A concrete nonvacuity witness is d=1, one cell with vertices 0 and 1. Its integer translates meet only at an endpoint or coincide; all Mesh fields hold. For d=0 the ambient space has one point and a valid mesh has one cell, diameter and size zero. No integration, duality, weak compactness or support trap applies. All hypotheses have standard geometric meanings.

Mechanical check: `python3 tools/mfg.py coherence` completed with no warning for this declaration and no nullary-Prop warning. It exited 1 only because `docs/ledger.csv` is stale; five open-task warnings concerned other notes, and 388 missing upstream-note links were reported globally. No generated file was refreshed. This is a statement audit, not a new build or kernel-replay receipt.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.
