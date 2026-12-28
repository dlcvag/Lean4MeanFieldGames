# Fidelity comparison: Mesh-Zero-Dim-Size

## Premises first — recorded before reading the statement or Lean

The citation metadata has `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, or standing conventions, and no literature citation to verify. Under plan.md section 7, the project-lemma ruling therefore requires an independent mathematical proof sketch and an explicit no-printed-source disclosure. I will not attribute premises inferred from the implementation to an external source. The intended setting suggested by the requested declaration names is a finite simplicial mesh of a unit cube; the integration results require checking measurability/integrability, the positivity results require nondegeneracy (and positive dimension for diameter), and dimension zero must be checked separately. All mesh and function quantifiers must be universal, with no hidden regularity assumptions. The half-open/closed comparison should be equality of Lebesgue restrictions, including the empty coordinate type.

## Binder and bundled-hypothesis inventory

There is no external source. `ruled` rows refer to the explicit project-lemma permission in plan.md section 7, not to an invented source assumption. The note explicitly declares its project-lemma scope and carries the tag.

| Binder or hypothesis | Classification |
|---|---|
| dimension fixed to 0 (no implicit variable d) | ruled (plan.md section 7, project lemmas) |
| T : Mesh 0, universally quantified | ruled (plan.md section 7, project lemmas) |
| T.card : ℕ, finite number of cells | ruled (plan.md section 7, project lemmas) |
| T.vertex : Fin T.card → Fin (d+1) → (Fin d → ℝ) | ruled (plan.md section 7, project lemmas) |
| T.affineIndependent : ∀ i, AffineIndependent ℝ (T.vertex i) | ruled (plan.md section 7, project lemmas) |
| T.cover : union over all i of convexHull(range(vertex i)) = Icc 0 1 | ruled (plan.md section 7, project lemmas) |
| T.interior_disjoint : ∀ i j, i ≠ j → Disjoint (interior K_i) (interior K_j) | ruled (plan.md section 7, project lemmas) |
| T.conforming : ∀ i j k, (i ≠ j ∨ k ≠ 0) → ∃ S ⊆ Fin(d+1), frontier K_i ∩ frontier(shift k K_j) = convexHull(vertex i image S) | ruled (plan.md section 7, project lemmas) |

The finite index types, product coordinate space, real scalars, Lebesgue measure and inferred finite/measurable/topological instances are the standard typing implementation, with no additional project-defined bundled assumptions. No shape-regularity parameter or IsShapeRegular premise occurs.

## Independent proof and note-to-Lean comparison

In R^0 every pair of vertices has difference zero and Euclidean norm zero (the dot product is an empty sum). Each diameter is a maximum of a nonempty finite family of zeros. Covering implies at least one cell, so the global size is likewise a maximum of a nonempty finite family of zeros. No empty supremum fallback is used.

The displayed signature in the note agrees with the actual declaration in lean/NumericsBase/FiniteElements/MeshGeometry.lean, including its quantifier order and endpoints. No challenge was supplied for this theorem. Its Fidelity claim that the mesh definitions still live outside Spec/Interface is stale: Mesh.lean now re-exports NumericsBase.Spec.FiniteElements.Mesh. This is a documentation defect, not evidence of a changed theorem signature.

## Definitions, nonvacuity, dependencies and traps

I inspected all six Mesh fields in lean/NumericsBase/Spec/FiniteElements/Mesh.lean, not just the bundled name. Body: PASS—cell is the convex hull of the vertex range, and shift is addition of the coordinatewise integer cast. Carrier: PASS—these are subsets and maps of R^d; finite product topology agrees with Euclidean topology. Representative independence: PASS—there is no quotient or representative choice. Characterization: PASS for the named periodic mesh; conformity in both orders of i,j enforces the corresponding face condition on both cells. Choice: PASS—there is no chosen cell or witness built into these definitions. The existential face subset can depend on T,i,j,k; none of these target conclusions selects it.

The metric definitions also pass these five checks: euclideanNorm is sqrt of the sum of squares (not the product sup norm); diam is the maximum of vertex-pair distances, which equals the full convex-hull diameter by expanding two convex combinations and applying the triangle inequality; size is the maximum over cells. Both indexing sets are finite and nonempty, so conditional supremum junk values are excluded. No division occurs.

Nonvacuity: the file contains the explicit private Lean witness nonempty_mesh_zero with card=1 and its only vertex 0. All six fields are satisfied: the cube and cell are the singleton whole space, distinct indices and nonzero zero-dimensional lattice vectors do not exist. In dimension one, intervals [0,1/2] and [1/2,1], with their two distinct endpoints each, give a concrete two-cell periodic conforming mesh; their translated intersections are endpoints or empty, all vertex faces. This also witnesses the distinct-index premises. The one-cell interval [0,1] with k=1 witnesses a nonempty translated frontier intersection. For d=0 the distinct/translated premises are impossible, a legitimate empty case rather than global vacuity.

Conclusion dependencies: no existential estimate constant or free witness is asserted. The conclusion depends only on the displayed dimension, mesh, indices, translation and function where present; there is no hidden uniformity claim. These are elementary geometry/assembly targets, not substitutes for interpolation error or convergence theorems. The prose is readable in ordinary mathematical terminology. Compact-support density, scalar duality and weak L¹ compactness traps do not occur. No derivative, division, or Bochner integral occurs in this target, so their junk-value traps do not occur.

Mechanical check: `python3 tools/mfg.py coherence` was run read-only. It printed no warning for this statement or its closure, including no argument-free Prop definition warning. It exited 1 because the built book and status editions are out of date; five open-task warnings concern other notes, and 422 missing upstream notes were reported globally. These unrelated repository conditions were not changed. The inspected Mesh fields contain no fixed proposition disguising an assumed theorem. This audit inspected source and proof text; it did not rebuild or replay Lean.

## Verdict and reasons

Verdict: PASS

The explicitly disclosed project lemma is true in its full stated scope, matches Lean, and is justified by the independent proof above. The stale explanation for having no challenge should be updated separately, but does not change the statement or this mathematical verdict. No counterexample was found.
