## Premises reconstructed from the local setting

The ledger identifies a local result. Take any natural dimension d and any
periodic simplicial mesh T as in Periodic-Simplicial-Mesh.md. Finitely many
closed convex hulls of d+1 affinely independent real vertices cover exactly
the closed unit cube and have pairwise disjoint interiors. For every ordered
cell pair and integer translation except a cell against itself at zero shift,
the common frontier portion is the hull of some subset of the first cell's
vertices. No regularity bound or refinement sequence is assumed.

For every cell index i ask for strictly positive ambient Lebesgue volume.

I checked literature/books/foundations/ErnGuermond2021.pdf, Definition 7.1
and Chapter 8 (meshsize and Definition 8.11). These supply geometric background.
The book starts simplices at d ≥ 1 and its matching condition concerns
codimension-one intersections. The periodic convention comes from the local
definition, not a claim that the book imposes it.

## Source and note

The note identifies this as a project lemma. I checked the cited Definitions
8.4 and 8.6 on pp. 91–92 as well as 7.1 and 8.11. The book permits a general
Lipschitz domain and distinguishes simplicial and affine meshes. The note
explicitly limits the result to the local cube mesh. The table uses “source”
for the local claim and “standing” for its mesh conventions. Periodicity is
part of that object even when the proof uses less.

| Binder or hypothesis | Classification |
| --- | --- |
| d, implicit natural dimension | source |
| T, arbitrary Mesh d | source |
| T.card, natural cell count | standing |
| T.vertex, d+1 real d-vectors for each index | standing |
| T.affineIndependent, over ℝ for every cell | standing |
| T.cover, union equal to the closed cube | standing |
| T.interior_disjoint, for all unequal indices | standing |
| T.conforming, for all i,j,k with i ≠ j or k ≠ 0, some vertex subset S depending on i,j,k gives the common frontier portion | standing |
| i : Fin T.card | source |

## Note and Lean

`Mesh.volume_cell_pos` in
`lean/NumericsBase/FiniteElements/MeshGeometry.lean:136` and the
same target in `Challenges/NumericsBase/FiniteElements/MeshGeometry.lean`
agree on the listed quantifiers and conclusion. In
`lean/NumericsBase/Spec/FiniteElements/Mesh.lean`, cell is the real convex
hull of the vertex range and shift adds the integer vector coordinatewise.
These are actual sets and maps with no representative or choice ambiguity.

The target `0 < volume (T.cell i)` concerns ambient product Lebesgue
measure. The d independent edge vectors span the ambient space, so the
barycenter with strictly positive weights lies in an open subset of the
cell. This gives strict positivity, stronger than nonemptiness. In dimension
zero the point has mass one by the empty product. The cell is compact,
so infinity cannot make the inequality trivial. No reciprocal is taken.

For a concrete mesh take [0,1/2] and [1/2,1] in dimension one. Each
endpoint pair is independent in the affine sense. Interiors are disjoint,
the union is exact, and allowed integer translates meet only at endpoints
or miss, giving singleton or empty vertex subsets. Each has measure 1/2.

No witness or auxiliary constant is quantified in the conclusion. Its only
inputs are those listed above. The hypotheses have direct geometric meanings.
No derivative, division, support condition, dual identification, vector
integration or weak compactness principle enters. `mfg.py coherence` gave
no warning for this statement or its closure. It flagged stale book and
status editions separately.

Verdict: PASS

The two Lean statements give the full local claim with the stated scope
and no additional hypothesis or fallback value.
