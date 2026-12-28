# Mesh-Cell-Intersection-Convex-Hull

## Source premises and quantifiers

The local source is docs/proposals/FE-MESH-GEOMETRY.md, readable statements and mesh conventions. Compare literature/books/foundations/ErnGuermond2021.pdf, ch. 8, especially p. 94 on matching cells. Periodicity is a local adaptation. In each natural dimension take any finite mesh of closed full-dimensional simplices with d+1 affinely independent vertices each, union exactly the closed unit cube, distinct interiors disjoint pairwise. For each ordered pair and integer translate other than the identical indexed copy, the common frontier is the hull of some subset of the first vertex list, possibly empty. No refinement sequence or shape bound. For every pair of indices i,j, even equal, take the hull of exactly the common vertex points. It must equal the whole intersection, including the empty case.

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
| i, first index in Fin T.card | source |
| j, second index in Fin T.card | source |

Verdict: PASS

**Source and scope.** I checked Ern and Guermond, Definition 7.1 (p. 75, d ≥ 1 and independent edge vectors), Definition 8.4 (pp. 91–92, finite cover and disjoint interiors), Definition 8.6 (p. 92, simplicial and affine separately), Definition 8.11 and the observation after Proposition 8.12 (p. 94). Matching there concerns entire codimension-one interfaces. The observation describes lower-dimensional contacts too. The book allows other domains and geometries and does not impose lattice matching. The note expressly states a local lemma, with the cube, affine cells and periodicity fixed by the proposal. Its separate treatment of d = 0 is appropriate.

**Note and Lean.** I compared `lean/NumericsBase/Spec/FiniteElements/Mesh.lean` and the matching target signatures in `lean/NumericsBase/FiniteElements/MeshGeometry.lean` and `Challenges/NumericsBase/FiniteElements/MeshGeometry.lean`. A cell is the real convex hull of its vertex range in coordinate space. The conformity subset may depend on both indices and the shift. No shape, size or refinement constraint is hidden in the bundle. Both signatures for `cell_inter_cell_eq_convexHull` intersect the two point ranges before taking the hull. This permits different local numbering. The equality has no free constant or existential witness.

**Strength and boundary cases.** For distinct cells full dimension makes each the closure of its interior, so disjoint interiors force all contact onto both frontiers. Apply conformity at zero shift in both orders. Each resulting subset is affinely independent, so its points are exactly the extreme points of that same contact set. They thus belong to both vertex lists. Conversely all common vertices lie in the convex intersection. This proves the full equality beyond the one-sided subset condition. Equal indices reduce to the definition, including the unique cell in dimension zero. A partition into thirds in dimension one meets all mesh conditions, including endpoint matching across integer shifts. Adjacent cells share a singleton and the two outer cells have empty intersection and empty common hull.

The notation is standard and the displayed equality is the full local target. No integral, derivative, division or vector-valued analytic hypothesis enters. There is no support, scalar duality or weak L¹ compactness step.

## Mechanical checks

`mfg.py coherence` gave no warning for this statement or its closure, including no fixed proposition hidden as a hypothesis. The two failures concern stale book and status editions. The upstream coverage count is repository-wide.
