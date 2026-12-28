# Mesh-Translated-Cells-Frontier-Intersection

## Source premises and quantifiers

The local source is docs/proposals/FE-MESH-GEOMETRY.md, readable statements and mesh conventions. Compare literature/books/foundations/ErnGuermond2021.pdf, ch. 8, especially p. 94 on matching cells. Periodicity is a local adaptation. In each natural dimension take any finite mesh of closed full-dimensional simplices with d+1 affinely independent vertices each, union exactly the closed unit cube, distinct interiors disjoint pairwise. For each ordered pair and integer translate other than the identical indexed copy, the common frontier is the hull of some subset of the first vertex list, possibly empty. No refinement sequence or shape bound. For every i,j and every integer vector k with i ≠ j or k ≠ 0, the intersection with the second cell translated by k equals the intersection of the two frontiers.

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
| k, integer vector on Fin d | source |
| h, i ≠ j or k ≠ 0 | source |

Verdict: PASS

**Source and scope.** I checked Ern and Guermond, Definition 7.1 (p. 75, d ≥ 1 and independent edge vectors), Definition 8.4 (pp. 91–92, finite cover and disjoint interiors), Definition 8.6 (p. 92, simplicial and affine separately), Definition 8.11 and the observation after Proposition 8.12 (p. 94). Matching there concerns entire codimension-one interfaces. The observation describes lower-dimensional contacts too. The book allows other domains and geometries and does not impose lattice matching. The note expressly states a local lemma, with the cube, affine cells and periodicity fixed by the proposal. Its separate treatment of d = 0 is appropriate.

**Note and Lean.** I compared `lean/NumericsBase/Spec/FiniteElements/Mesh.lean` and the matching target signatures in `lean/NumericsBase/FiniteElements/MeshGeometry.lean` and `Challenges/NumericsBase/FiniteElements/MeshGeometry.lean`. A cell is the real convex hull of its vertex range in coordinate space. The conformity subset may depend on both indices and the shift. No shape, size or refinement constraint is hidden in the bundle. For `cell_inter_shift_cell_eq_frontier_inter`, shift adds the integer vector coordinatewise in ℝ. Both signatures take the frontier of the translated image, and give equality of sets for exactly the stated disjunction. There are no output witnesses or constants.

**Strength and boundary cases.** At zero shift use pairwise disjoint interiors. Otherwise a coordinate moves by at least one unit, separating the open cubes. A common point interior to either cell would meet the other interior in every neighborhood since full-dimensional closed simplices are closures of their interiors. Closedness gives the converse inclusion. This argument needs no conformity witness. On [0,1] with one cell and shift 1 the contact is {1}, with shift 2 it is empty. Two half intervals give contact at 1/2 for distinct indices and zero shift. Dropping h would admit the same interval twice, with interior points missing on the right. In dimension zero only one cell and zero shift exist, so h is impossible as disclosed.

The notation is standard and the displayed equality is the full local target. No integral, derivative, division or vector-valued analytic hypothesis enters. There is no support, scalar duality or weak L¹ compactness step.

## Mechanical checks

`mfg.py coherence` gave no warning for this statement or its closure, including no fixed proposition hidden as a hypothesis. The two failures concern stale book and status editions. The upstream coverage count is repository-wide.
