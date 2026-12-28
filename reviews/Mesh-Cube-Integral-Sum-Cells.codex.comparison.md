# Mesh-Cube-Integral-Sum-Cells

## Source premises and quantifiers

The local source is docs/proposals/FE-MESH-GEOMETRY.md, readable statements and mesh conventions. Compare literature/books/foundations/ErnGuermond2021.pdf, ch. 8, especially p. 94 on matching cells. Periodicity is a local adaptation. In each natural dimension take any finite mesh of closed full-dimensional simplices with d+1 affinely independent vertices each, union exactly the closed unit cube, distinct interiors disjoint pairwise. For each ordered pair and integer translate other than the identical indexed copy, the common frontier is the hull of some subset of the first vertex list, possibly empty. No refinement sequence or shape bound. For any real normed vector space E and any E-valued function on coordinate space Bochner integrable on the cube, the volume integral equals the finite sum over all closed cells. Check especially whether the integrals exist in E.

| Binder or hypothesis | Classification |
|---|---|
| d, natural dimension | source |
| T, periodic simplicial mesh in dimension d | source |
| Mesh.card, finite cell count | standing |
| Mesh.vertex, d+1 coordinate points per cell | standing |
| Mesh.affineIndependent, every vertex list | standing |
| Mesh.cover, union exactly the closed cube | standing |
| Mesh.interior_disjoint, all distinct indices | standing |
| Mesh.conforming, every ordered pair and integer shift except the identical copy admits a first-cell vertex subset spanning the common frontier | standing |
| E, target type | source |
| NormedAddCommGroup E | source |
| NormedSpace ℝ E | source |
| f, function on the ambient coordinate space into E | source |
| hf, IntegrableOn f on the closed cube for volume | source |
| i, summation over Fin T.card | source |
| x, variable of integration in both terms | source |

Verdict: PASS

**Source and scope.** I checked Ern and Guermond, Definition 7.1 (p. 75, d ≥ 1 and independent edge vectors), Definition 8.4 (pp. 91–92, finite cover and disjoint interiors), Definition 8.6 (p. 92, simplicial and affine separately), Definition 8.11 and the observation after Proposition 8.12 (p. 94). Matching there concerns entire codimension-one interfaces. The observation describes lower-dimensional contacts too. The book allows other domains and geometries and does not impose lattice matching. The note expressly states a local lemma, with the cube, affine cells and periodicity fixed by the proposal. Its separate treatment of d = 0 is appropriate.

**Note and Lean.** I compared `lean/NumericsBase/Spec/FiniteElements/Mesh.lean` and the matching target signatures in `lean/NumericsBase/FiniteElements/MeshGeometry.lean` and `Challenges/NumericsBase/FiniteElements/MeshGeometry.lean`. A cell is the real convex hull of its vertex range in coordinate space. The conformity subset may depend on both indices and the shift. No shape, size or refinement constraint is hidden in the bundle. Both signatures for `setIntegral_Icc_eq_sum_cell` use the pointwise closed cube and Lebesgue volume, summing over every index. No constants, chosen representatives or witnesses occur. The sum and integral binders depend only on the indicated domain and mesh.

**Target space and defaults.** The proposal's ordinary Bochner reading needs care. The Statement explicitly separates the genuine Banach-space identity from the degenerate extension. Mathlib/MeasureTheory/Integral/Bochner/Basic.lean, `integral_of_not_completeSpace`, makes every term zero for incomplete E even under hf. For instance the constant first basis vector in finitely supported sequences with the ℓ¹ norm has ordinary integral that vector on [0,1], while Lean returns zero. Thus this result cannot justify ordinary assembly in an arbitrary incomplete space. The pass is for the qualified statement, which retains the full Banach result and discloses this limitation in the statement itself.

**Strength and nonvacuity.** For complete E, hf restricts to each measurable cell by containment. The finite cover overlaps only on null simplex boundaries, so restricted volume adds and Bochner integration gives the exact equality. With two half intervals and f(x)=(1,x) in ℝ² the cell values (1/2,1/8) and (1/2,3/8) add to (1,1/2). In dimension zero the unique cell is the cube.

The notation is standard and the displayed equality is the full local target. No derivative or division fallback enters. There is no support, scalar duality or weak L¹ compactness step.

## Mechanical checks

`mfg.py coherence` gave no warning for this statement or its closure, including no fixed proposition hidden as a hypothesis. The two failures concern stale book and status editions. The upstream coverage count is repository-wide.
