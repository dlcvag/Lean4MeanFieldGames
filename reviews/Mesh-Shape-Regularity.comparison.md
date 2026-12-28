# Fidelity comparison: Mesh-Shape-Regularity

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: an unpublished manuscript, “Meshes and finite element spaces”, lines 896–910. Fix a spatial dimension d and a periodic conforming simplicial mesh of the unit cube. Every cell is a closed, full-dimensional simplex; the cells cover the torus, interiors are disjoint, and opposite faces match. For every cell K, h_K is its Euclidean diameter and rho_K its largest inscribed-ball radius. A family is delta-shape-regular when a single delta > 1, independent of the family index, bounds h_K/rho_K for every cell of every mesh. For a finite mesh, h is the maximum of h_K. Conformity means intersections are common faces, including across lattice translates. Nestedness and h_k -> 0 are assumptions on a sequence, not on one mesh or on the geometric common-face identity. These notes have empty source metadata; this passage supplies the relevant mathematical benchmark rather than an invented bibliography entry.

## Comparison and verdict

Verdict: FAIL

The note's Statement accurately translates the Lean body, but the predicate on its full declared carrier does not characterize source shape regularity. Positivity is only advice in the note's Fidelity paragraph, not part of the definition or its type.

Supplementary citation check after the initial paper reconstruction: Ern–Guermond, `literature/books/foundations/ErnGuermond2021.pdf`, Lemma 11.1 and Definition 11.2, printed pp.123–125, uses rho_K for the **diameter** of the largest inscribed ball. Its parameter bounds h_K/rho_K. The paper uses **radius** instead. Thus the note's unqualified claim to match Ern–Guermond with the same parameter also misses a factor of two; this is a convention difference, not a misprint in that source.

Counterexamples: take the valid one-interval mesh K=[0,1], with diameter 1. At delta=0, Lean computes 1/0=0; choose c=0. The only y with Euclidean distance at most zero is c, so `IsShapeRegular T 0` holds although a source shape parameter must be positive (the paper requires >1). At delta=-1, the radius is -1 and the implication has an impossible antecedent, so the predicate again holds. Moreover, at the positive parameter delta=3/2, Ern–Guermond has h/rho=1<=3/2, but Lean requires an interval of radius 2/3 inside [0,1], which is impossible. In paper conventions the corresponding parameter is twice the book's parameter.

Definition sub-verdicts:
- Body: FAIL as a standalone shape-regularity predicate; PASS only as the raw ball-inclusion formula explicitly printed in the note.
- Carrier/type: FAIL for the source concept on unrestricted real delta; a positive parameter is missing.
- Independence of representatives: PASS; cells are geometric convex hulls and the condition is invariant under cell and vertex relabelling.
- Characterization: FAIL on delta<=0 and, for a claimed identical book parameter, at delta=3/2 above. For delta>0 with the paper's radius convention, compact simplices attain the inradius and the ball condition is equivalent to h<=delta rho.
- Arbitrary choice/junk: FAIL due to division-by-zero and negative-radius vacuity. The existential center itself is ordinary geometry and not an arbitrary chosen output.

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
| δ : ℝ | source | Numerical shape parameter, but its source positivity restriction is absent. |
| i : Fin T.card (body) | source | Every cell, not an existentially selected good cell. |
| c : Fin d → ℝ (body witness) | source | An inscribed-ball center, allowed to depend on T, delta and i. |
| y : Fin d → ℝ (body) | source | Every point of the proposed closed ball. |
| euclideanNorm (y-c) ≤ T.diam i / δ (body implication) | source | Membership in the ball, meaningful for the source only with positive radius. |

The project-defined closure was opened: `euclideanNorm`, `simplexHull`, `shift`, all six fields of `Mesh`, `Mesh.cell`, and `Mesh.diam` in `lean/NumericsBase/Spec/FiniteElements/Mesh.lean`. There is no hidden shape-regularity or refinement assumption in `Mesh`. The coordinate norm is explicitly sqrt(sum x_i²), not the default sup norm. A finite simplex has diameter equal to the largest vertex distance: express two points as convex combinations, apply the triangle inequality to the double convex combination of vertex differences, and obtain the bound by the maximum vertex distance; the reverse inequality follows because vertices belong to the simplex. The two finite suprema are genuine maxima, not conditionally-complete-order junk values. The vertex-pair index set is nonempty even when d=0. `cover` implies the cell index set is nonempty because the cube contains 0.

A concrete nonvacuity witness is d=1, one cell with vertices 0 and 1. Its integer translates meet only at an endpoint or coincide; all Mesh fields hold. For d=0 the ambient space has one point and a valid mesh has one cell, diameter and size zero. No integration, duality, weak compactness or support trap applies. All hypotheses have standard geometric meanings.

Mechanical check: `python3 tools/mfg.py coherence` completed with no warning for this declaration and no nullary-Prop warning. It exited 1 only because `docs/ledger.csv` is stale; five open-task warnings concerned other notes, and 388 missing upstream-note links were reported globally. No generated file was refreshed. This is a statement audit, not a new build or kernel-replay receipt.

The family-level uniformity is not supplied by this one-mesh definition: it must subsequently be expressed by choosing one positive delta before quantifying over meshes. Repair requires a positive-parameter contract and an explicit radius/diameter convention; no code or source record was edited during this audit.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.
