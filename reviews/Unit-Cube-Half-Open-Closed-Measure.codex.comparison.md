# Fidelity comparison: Unit-Cube-Half-Open-Closed-Measure

## Premises first — recorded before reading the statement or Lean

The citation metadata has `sources: []`. There is no cited printed source from which to reconstruct premises, quantifiers, or standing conventions, and no literature citation to verify. Under plan.md section 7, the project-lemma ruling therefore requires an independent mathematical proof sketch and an explicit no-printed-source disclosure. I will not attribute premises inferred from the implementation to an external source. The intended setting suggested by the requested declaration names is a finite simplicial mesh of a unit cube; the integration results require checking measurability/integrability, the positivity results require nondegeneracy (and positive dimension for diameter), and dimension zero must be checked separately. All mesh and function quantifiers must be universal, with no hidden regularity assumptions. The half-open/closed comparison should be equality of Lebesgue restrictions, including the empty coordinate type.

## Binder and bundled-hypothesis inventory

There is no external source. `ruled` rows refer to the explicit project-lemma permission in plan.md section 7, not to an invented source assumption. The note explicitly declares its project-lemma scope and carries the tag.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, universally quantified, including zero | ruled (plan.md section 7, project lemmas) |

The finite index types, product coordinate space, real scalars, Lebesgue measure and inferred finite/measurable/topological instances are the standard typing implementation, with no additional project-defined bundled assumptions. No shape-regularity parameter or IsShapeRegular premise occurs.

## Independent proof and note-to-Lean comparison

For d>0 the difference between the product closed and half-open cubes is contained in the finite union of coordinate hyperplanes x_m=1, each Lebesgue null. Equivalently each real Ico 0 1 is almost everywhere equal to Icc 0 1 and finite products preserve that equality. Restricting a measure to almost-everywhere equal measurable sets gives equal measures. For d=0 both products are the entire singleton space, so equality holds literally and the measure has mass 1. The Lean proof follows the product argument.

The displayed signature in the note agrees with the actual declaration in lean/NumericsBase/FiniteElements/MeshGeometry.lean, including its quantifier order and endpoints. The challenge in Challenges/NumericsBase/FiniteElements/MeshGeometry.lean has the same statement and imports Mathlib alone. In particular the left set is a product of real half-open intervals, not the order interval Ico in the product partial order. These are different notions in several dimensions, and the implementation correctly uses Set.pi.

## Definitions, nonvacuity, dependencies and traps

Conclusion dependencies: no existential estimate constant or free witness is asserted. The conclusion depends only on the displayed dimension, mesh, indices, translation and function where present; there is no hidden uniformity claim. These are elementary geometry/assembly targets, not substitutes for interpolation error or convergence theorems. The prose is readable in ordinary mathematical terminology. Compact-support density, scalar duality and weak L¹ compactness traps do not occur. No derivative, division, or Bochner integral occurs in this target, so their junk-value traps do not occur.

Mechanical check: `python3 tools/mfg.py coherence` was run read-only. It printed no warning for this statement or its closure, including no argument-free Prop definition warning. It exited 1 because the built book and status editions are out of date; five open-task warnings concern other notes, and 422 missing upstream notes were reported globally. These unrelated repository conditions were not changed. The inspected Mesh fields contain no fixed proposition disguising an assumed theorem. This audit inspected source and proof text; it did not rebuild or replay Lean.

## Verdict and reasons

Verdict: PASS

The explicitly disclosed project lemma is true in its full stated scope, matches Lean, and is justified by the independent proof above. No counterexample was found.
