# Fidelity comparison: Mesh-One-Le-Card

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

No printed source is claimed (citation metadata: sources empty; Fidelity explicitly calls this a project lemma). Independent intended premises: for every finite simplicial mesh covering a nonempty unit cube, the number of cells is at least one. Ern and Guermond, Finite Elements I (2021), local PDF literature/books/foundations/ErnGuermond2021.pdf, Chapter 8, Definition 8.4 (printed p. 91), pp. 92–93, and Chapter 11 pp. 123–124: a mesh is a finite collection of closed cells covering the closure of a Lipschitz domain in real coordinate space. Each cell has a nonempty Lipschitz interior; distinct interiors are disjoint. Cells are smooth diffeomorphic images of a full-dimensional reference polyhedron; in the affine simplicial case they are nondegenerate simplices. Mesh size is the maximum of Euclidean cell diameters. For distinct cells their intersection equals the intersection of their boundaries (p. 93). These assumptions are universal in the mesh and its cells, not existential regularity assumptions. The source does not state periodic translates or zero-dimensional conventions.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: PASS — The stated mesh property agrees with the Lean signature and has a non-vacuous independent geometric proof.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| d : ℕ | ruled | plan.md §7 project-lemma/restricted-case ruling; all finite coordinate dimensions, including the checked zero-dimensional case. |
| T : Mesh d | ruled | plan.md §7: explicitly named periodic simplicial mesh; fields expanded below. |
| T.card : ℕ | typing | Finite collection represented by a natural number and Fin card indices. |
| T.vertex : ∀ i : Fin T.card, Fin (d+1) → (Fin d → ℝ) | ruled | plan.md §7, restricted cases/project lemmas: concrete affine simplicial unit-cube mesh; all vertices and cells are quantified. |
| T.affineIndependent : ∀ i, AffineIndependent ℝ (T.vertex i) | standing | Nondegenerate full-dimensional simplices, Ern–Guermond §8.1–8.2; intrinsic to the project mesh. |
| T.cover : union of all cells = [0,1]^d | ruled | plan.md §7 restricted cases/project lemmas: specialize the mesh covering axiom to the closed unit cube. |
| T.interior_disjoint : ∀ i j, i ≠ j → disjoint cell interiors | standing | Mesh nonoverlap, Ern–Guermond Definition 8.4; intrinsic to the project mesh. |
| T.conforming : ∀ i j k, (i ≠ j ∨ k ≠ 0) → ∃ S, frontier intersection = convex hull of T.vertex i on S | ruled | plan.md §7 restricted cases/project lemmas: the explicitly named periodic conforming simplicial subclass. All integer k, vertex subsets S and index conditions are included; no unproved fixed proposition is hidden here. |

## Comparison and independent proof

Source against note: the note explicitly says no source prints this project lemma and has the required `project-lemma` tag. Note against Lean: both quantify over every d and every T and conclude 1≤T.card. Pick the origin of the cube. Cover puts it in some cell, yielding an index below card, so card≥1. The assertion has no existential output or numerical constant depending on hidden data.

Non-vacuity: in dimension zero take card=1 and the only vertex at the unique point. Affine independence of a singleton and cover hold; disjointness and conformity have impossible distinct-index/nonzero-shift antecedents. The file also contains `nonempty_mesh_zero` with exactly this witness. In dimension one, the single interval [0,1] is a mesh. The result prevents, rather than exploits, an empty supremum.
## Definition closure, readability, and pitfalls

Read `lean/NumericsBase/Spec/FiniteElements/Mesh.lean` and the actual targets in `MeshGeometry.lean`. The six Mesh fields above are the complete bundle; there is no shape-regularity field and no assumed positivity of size. `Mesh.IsShapeRegular` is not in these statement closures. The conforming field is stronger than needed for these elementary results, but is part of the explicitly named periodic conforming mesh class, covered by the restricted-case ruling, not a disguised conclusion.

Definition checks: **body PASS** — `cell` is the convex hull of all vertices, `shift k x=x+k`, and the Euclidean norm is sqrt(sum of coordinate squares). **Carrier PASS** — finite real coordinate space; its default sup-norm topology equals the Euclidean topology, while distances explicitly use the Euclidean norm. **Representatives PASS** — no quotient representative is chosen; cell geometry and diameters are invariant under relabelling vertices/cells. **Characterization PASS** for the mesh subclass actually named — affine independence gives nondegenerate full-dimensional simplices; cover forces every cell into the cube. Conformity in both ordered index directions identifies common faces. **Choice PASS** — the finite nonempty vertex maximum is canonical; cover guarantees a nonempty cell maximum. Real sqrt is applied only to nonnegative sums of squares. There are no derivatives, integrals or divisions in these targets.

No function-support, duality, vector-valued integrability, or weak-L¹ compactness trap applies. These are explicitly elementary mesh results, not claims to prove an interpolation or finite-element convergence theorem. The notes' statement that these definitions remain outside Spec is stale: the definitions have moved to Spec, as recorded in `docs/SPEC_CHANGES.md` (the extraction entry listing Mesh). This does not change the mathematical signatures. No challenge is supplied for these targets.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement and no nullary-Prop warning in these targets. It exited 1 because the built book edition is out of date; its five task-status warnings concern FGU/GPSM notes outside this batch, and it reported 388 unnoted upstream declarations globally. That global failure is not evidence of a fault in this theorem. No build, audit registration, approval, review command, or git write was performed. This comparison checks fidelity, not a new kernel replay.
