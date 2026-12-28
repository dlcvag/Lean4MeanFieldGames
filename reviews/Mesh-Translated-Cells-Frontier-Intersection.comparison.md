# Fidelity comparison: Mesh-Translated-Cells-Frontier-Intersection

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Ern and Guermond, Finite Elements I (2021), local PDF literature/books/foundations/ErnGuermond2021.pdf, Chapter 8, Definition 8.4 (printed p. 91), pp. 92–93, and Chapter 11 pp. 123–124: a mesh is a finite collection of closed cells covering the closure of a Lipschitz domain in real coordinate space. Each cell has a nonempty Lipschitz interior; distinct interiors are disjoint. Cells are smooth diffeomorphic images of a full-dimensional reference polyhedron; in the affine simplicial case they are nondegenerate simplices. Mesh size is the maximum of Euclidean cell diameters. For distinct cells their intersection equals the intersection of their boundaries (p. 93). These assumptions are universal in the mesh and its cells, not existential regularity assumptions. The source does not state periodic translates or zero-dimensional conventions. For a periodic adaptation, assume the integer translates also have pairwise disjoint interiors; quantify over both cell indices and every integer translation, excluding the identical indexed translate. The printed source itself only asserts the unshifted intersection fact.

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
| i : Fin T.card | source | First cell, universally quantified. |
| j : Fin T.card | source | Second cell, universally quantified. |
| k : Fin d → ℤ | ruled | plan.md §7 restricted cases; explicitly disclosed periodic adaptation. |
| h : i ≠ j ∨ k ≠ 0 | standing | Exclude the identical indexed translate; necessary for the boundary-intersection identity. |

## Comparison and independent proof

Source against note: Ern–Guermond p. 93 gives the unshifted boundary-intersection fact; Fidelity explicitly labels this a periodic adaptation. Note against Lean: the entire set equality, not merely an inclusion, is present, for every pair of indices and integer k satisfying the disjunction. No conformity hypothesis is being used as the equality being proved: conformity only identifies the already-existing frontier intersection as a face.

For k=0 use disjoint cell interiors. For k≠0, cover puts the cell interiors inside (0,1)^d; the interiors of integer-translated unit cubes are disjoint. Every full-dimensional closed convex simplex equals the closure of its interior. If an intersection point lay in one interior, interior points of the other cell arbitrarily near it would contradict interior disjointness. Hence both intersecting points lie in both frontiers; the reverse inclusion follows from closedness. This proves the adaptation independently.

Non-vacuity: in d=1 use the single [0,1] cell, i=j and k=1; the intersection and both-frontier intersection are {1}. The excluded case i=j,k=0 would be false for this same cell: the left side is [0,1], the right side {0,1}. In d=0 the antecedent is impossible because the mesh has one cell and the lattice has only zero; this legitimate boundary case does not make the theorem vacuous in positive dimensions. There are no output witnesses or constants.
## Definition closure, readability, and pitfalls

Read `lean/NumericsBase/Spec/FiniteElements/Mesh.lean` and the actual targets in `MeshGeometry.lean`. The six Mesh fields above are the complete bundle; there is no shape-regularity field and no assumed positivity of size. `Mesh.IsShapeRegular` is not in these statement closures. The conforming field is stronger than needed for these elementary results, but is part of the explicitly named periodic conforming mesh class, covered by the restricted-case ruling, not a disguised conclusion.

Definition checks: **body PASS** — `cell` is the convex hull of all vertices, `shift k x=x+k`, and the Euclidean norm is sqrt(sum of coordinate squares). **Carrier PASS** — finite real coordinate space; its default sup-norm topology equals the Euclidean topology, while distances explicitly use the Euclidean norm. **Representatives PASS** — no quotient representative is chosen; cell geometry and diameters are invariant under relabelling vertices/cells. **Characterization PASS** for the mesh subclass actually named — affine independence gives nondegenerate full-dimensional simplices; cover forces every cell into the cube. Conformity in both ordered index directions identifies common faces. **Choice PASS** — the finite nonempty vertex maximum is canonical; cover guarantees a nonempty cell maximum. Real sqrt is applied only to nonnegative sums of squares. There are no derivatives, integrals or divisions in these targets.

No function-support, duality, vector-valued integrability, or weak-L¹ compactness trap applies. These are explicitly elementary mesh results, not claims to prove an interpolation or finite-element convergence theorem. The notes' statement that these definitions remain outside Spec is stale: the definitions have moved to Spec, as recorded in `docs/SPEC_CHANGES.md` (the extraction entry listing Mesh). This does not change the mathematical signatures. No challenge is supplied for these targets.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement and no nullary-Prop warning in these targets. It exited 1 because the built book edition is out of date; its five task-status warnings concern FGU/GPSM notes outside this batch, and it reported 388 unnoted upstream declarations globally. That global failure is not evidence of a fault in this theorem. No build, audit registration, approval, review command, or git write was performed. This comparison checks fidelity, not a new kernel replay.
