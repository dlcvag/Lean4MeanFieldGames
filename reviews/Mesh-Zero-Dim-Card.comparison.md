# Fidelity comparison: Mesh-Zero-Dim-Card

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

No printed source is claimed; this is a project lemma. Before reading its statement, reconstruct the zero-dimensional geometry: the ambient real coordinate space is a singleton. A full zero-simplex is that singleton, with nonempty interior. A finite covering by nonoverlapping such cells has exactly one cell. All zero-dimensional meshes are quantified universally.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: PASS — The stated mesh property agrees with the Lean signature and has a non-vacuous independent geometric proof.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| T : Mesh 0 | ruled | plan.md §7: explicitly named periodic simplicial mesh; fields expanded below. |
| T.card : ℕ | typing | Finite collection represented by a natural number and Fin card indices. |
| T.vertex : ∀ i : Fin T.card, Fin (d+1) → (Fin d → ℝ) | ruled | plan.md §7, restricted cases/project lemmas: concrete affine simplicial unit-cube mesh; all vertices and cells are quantified. |
| T.affineIndependent : ∀ i, AffineIndependent ℝ (T.vertex i) | standing | Nondegenerate full-dimensional simplices, Ern–Guermond §8.1–8.2; intrinsic to the project mesh. |
| T.cover : union of all cells = [0,1]^d | ruled | plan.md §7 restricted cases/project lemmas: specialize the mesh covering axiom to the closed unit cube. |
| T.interior_disjoint : ∀ i j, i ≠ j → disjoint cell interiors | standing | Mesh nonoverlap, Ern–Guermond Definition 8.4; intrinsic to the project mesh. |
| T.conforming : ∀ i j k, (i ≠ j ∨ k ≠ 0) → ∃ S, frontier intersection = convex hull of T.vertex i on S | ruled | plan.md §7 restricted cases/project lemmas: the explicitly named periodic conforming simplicial subclass. All integer k, vertex subsets S and index conditions are included; no unproved fixed proposition is hidden here. |

## Comparison and independent proof

Source against note: an explicitly tagged source-free project lemma, as permitted by plan.md §7. Note against Lean: T:Mesh 0 and T.card=1 match exactly. The ambient coordinate space has a single point, and every full zero-simplex and its interior is that point. Cover forces at least one cell. Two distinct cell indices would have the same nonempty interior, contradicting interior_disjoint. Thus there is exactly one.

Non-vacuity is constructive: card=1, the sole vertex at zero, singleton affine independence and cover; the other fields are vacuous on their excluded-pair antecedents. `nonempty_mesh_zero` in the inspected file confirms this witness. The theorem asserts cardinality, not uniqueness of all presentations in arbitrary dimensions. No witness or constant is returned.
## Definition closure, readability, and pitfalls

Read `lean/NumericsBase/Spec/FiniteElements/Mesh.lean` and the actual targets in `MeshGeometry.lean`. The six Mesh fields above are the complete bundle; there is no shape-regularity field and no assumed positivity of size. `Mesh.IsShapeRegular` is not in these statement closures. The conforming field is stronger than needed for these elementary results, but is part of the explicitly named periodic conforming mesh class, covered by the restricted-case ruling, not a disguised conclusion.

Definition checks: **body PASS** — `cell` is the convex hull of all vertices, `shift k x=x+k`, and the Euclidean norm is sqrt(sum of coordinate squares). **Carrier PASS** — finite real coordinate space; its default sup-norm topology equals the Euclidean topology, while distances explicitly use the Euclidean norm. **Representatives PASS** — no quotient representative is chosen; cell geometry and diameters are invariant under relabelling vertices/cells. **Characterization PASS** for the mesh subclass actually named — affine independence gives nondegenerate full-dimensional simplices; cover forces every cell into the cube. Conformity in both ordered index directions identifies common faces. **Choice PASS** — the finite nonempty vertex maximum is canonical; cover guarantees a nonempty cell maximum. Real sqrt is applied only to nonnegative sums of squares. There are no derivatives, integrals or divisions in these targets.

No function-support, duality, vector-valued integrability, or weak-L¹ compactness trap applies. These are explicitly elementary mesh results, not claims to prove an interpolation or finite-element convergence theorem. The notes' statement that these definitions remain outside Spec is stale: the definitions have moved to Spec, as recorded in `docs/SPEC_CHANGES.md` (the extraction entry listing Mesh). This does not change the mathematical signatures. No challenge is supplied for these targets.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement and no nullary-Prop warning in these targets. It exited 1 because the built book edition is out of date; its five task-status warnings concern FGU/GPSM notes outside this batch, and it reported 388 unnoted upstream declarations globally. That global failure is not evidence of a fault in this theorem. No build, audit registration, approval, review command, or git write was performed. This comparison checks fidelity, not a new kernel replay.
