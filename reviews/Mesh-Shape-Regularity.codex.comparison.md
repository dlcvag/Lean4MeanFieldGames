# Mesh shape regularity

## Source premises and quantifiers

I checked Ern and Guermond, *Finite Elements I*, in
`literature/books/foundations/ErnGuermond2021.pdf`. Definition 8.4 and the
affine mesh convention fix a Lipschitz domain in Euclidean space and finite
covers of its closure by closed cells with disjoint nonempty Lipschitz
interiors and affine geometric maps. Lemma 11.1 (pp. 123–124) uses the
Euclidean diameter h_K of K and the **diameter** ρ_K of a largest inscribed
ball. Both are positive in positive dimension.

Definition 11.2 (p. 124, (11.4)) takes a sequence of such meshes on the
same domain, indexed by a countable H with zero as its only accumulation
point. There must exist one finite σ such that for every h in H and every
cell K of that mesh, h_K / ρ_K ≤ σ. Thus σ is positive and may depend on
the family but cannot vary with h or K. No periodicity or simplex restriction
enters that definition. Example 11.3 gives ratio one for intervals.

Verdict: PASS

The Statement gives exactly the local closed-ball test. The Fidelity section
identifies the narrower mesh class and the change from a family to one mesh
with a supplied bound. Its ratio comparison is valid in the source's stated
scope d ≥ 1. The zero-dimensional extension needs separate interpretation below.

## Binders and hypotheses

| Binder or hypothesis | Classification |
| --- | --- |
| Implicit d : ℕ, including the singleton case discussed below | ruled (plan.md section 14, concrete Euclidean and periodic setting) |
| T : Mesh d, one periodic simplicial mesh at a time | ruled (plan.md section 7, restricted statements) |
| Mesh.card, finite cell count | standing |
| Mesh.vertex, each cell indexed by i with d + 1 coordinate vertices | ruled (plan.md section 7, simplicial restriction, Definition 8.6) |
| Mesh.affineIndependent, for every i the vertices span a nondegenerate simplex | standing |
| Mesh.cover, union exactly the closed unit cube | ruled (plan.md section 7, unit cube restriction) |
| Mesh.interior_disjoint, for all distinct i and j | standing |
| Mesh.conforming, for all i,j and integer shifts k with i ≠ j or k ≠ 0, some vertex subset S spans the frontier intersection | ruled (plan.md section 7, periodic conformity restriction) |
| δ : ℝ, supplied common bound in radius units | source |
| 0 < δ | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Mesh.IsShapeRegular) |
| Every i : Fin T.card | source |
| Some center c in Euclidean d-space for that cell | source |
| Every point y in Euclidean d-space | source |
| Distance from y to c at most T.diam i / δ | source |

The last three rows unpack inscribed-ball containment. Cell and vertex
indices use finite types to implement finite sets. No other project bundle
is involved.

## Source, note and Lean

The bibliography entry in `bibliography/proposed.bib:39` matches the PDF.
Definitions 8.4 and 8.6 (pp. 91–92) allow the stated specialization.
The extra matching condition applies also to nonzero translates of the
same cell. Interchanging cells and reversing the translation gives the
face condition from the other side. The note expressly names this setting.

- **Body — pass.** At `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:88`
  positivity is a conjunct. The center can depend on T, δ and i, and must
  work for every y, including the sphere. Taking y = c places the center
  in the closed convex hull. The explicit square root of the sum of squares
  implements Euclidean distance despite the coordinate type's sup norm.
- **Carrier — pass.** The predicate takes a mesh and a real parameter.
  The mesh fields at line 55 implement the restrictions in the Statement.
  Coverage of a nonempty cube precludes an empty index set. In positive
  dimension affine independence gives positive diameter and interior.
- **Representatives — pass.** Reindexing vertices preserves their convex
  hull and maximum pairwise distance. Reindexing cells preserves the
  universal test. There is no quotient representative to select.
- **Characterization — pass.** For two convex combinations of vertices,
  their difference is a convex combination of vertex differences with
  product weights. The triangle inequality bounds its length by the
  largest vertex distance, attained by a pair of vertices. Thus line 79's
  diameter computes h_K. In positive dimension the distance to the cell
  complement attains a positive maximum r on the compact cell. Closedness
  includes the limiting sphere. A ball of radius h_K/δ fits iff h_K/δ ≤ r,
  equivalently h_K/ρ_K ≤ δ/2 since ρ_K = 2r. Taking δ = 2σ works for all
  meshes at once, and conversely σ = δ/2 works. Choosing a different δ
  for each mesh would lose uniformity. The cited application in
  `lean/NumericsBase/FiniteElements/InterpolationDensity.lean:469–470`
  fixes δ outside the quantifier over k.
- **Arbitrary choices and junk values — pass.** The supremum ranges over
  a finite nonempty set even for d = 0. No selected center, fallback
  extremum or choice operator enters the predicate. At δ = 0 Lean's
  division convention cannot make the conjunction true. Negative δ fails
  the same first conjunct.

## Boundary checks and scope

For d = 0 the coordinate space consists of one point. One cell with that
single vertex covers the cube, is affinely independent and has no distinct
cell or nonzero shift to check. Its diameter is zero and every positive δ
works, exactly as the Statement's ball condition prescribes. There is no
largest finite inscribed radius there. The source ratio has no meaning
at this endpoint, so the Fidelity equivalence must be read with its d ≥ 1
qualification. The local ball predicate itself requires no such ratio.

For the single interval [0,1], the midpoint works at δ = 2, whereas δ = 1
would require a ball of length two. This tests both nonvacuity and sharp
boundary inclusion. The cited Kuhn witness at
`lean/NumericsBase/FiniteElements/MeshSequence.lean:409–411` indeed uses
2(d + 1)² independently of refinement.

The docstring and Statement are readable and agree. This is a definition
with no challenge or theorem target. Its use in interpolation supplies the
family quantifier. There are no derivatives, integrals, support conditions,
duality identifications, vector-valued estimates or compactness claims in
L¹ to check. `mfg.py coherence` issued no warning for this definition or
its closure, including no nullary proposition warning. Its two failures
concern stale book and status editions. The upstream count was global.
