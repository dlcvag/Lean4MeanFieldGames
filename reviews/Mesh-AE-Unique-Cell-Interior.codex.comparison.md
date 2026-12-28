# Mesh-AE-Unique-Cell-Interior

## Premises reconstructed from the geometry

Ern and Guermond, *Finite Elements I* (literature/books/foundations/ErnGuermond2021.pdf),
Def. 7.1, starts with d ≥ 1 and d+1 points whose differences from the first
are linearly independent. Their closed convex hull is the simplex. Chapter 8
uses meshes with disjoint cell interiors and defines h as the largest cell
diameter, using Euclidean distance over all point pairs. These are background
conventions. The local source is [[Periodic-Simplicial-Mesh]] and [[Mesh-Cell]].
Take any natural d (including zero) and any finite such triangulation T covering
the closed unit cube exactly. Distinct interiors are disjoint. For all i,j
and integer shifts k except i=j with k=0, the common frontier with the shifted
second cell is the hull of some subset of the first cell's vertices.
No regularity constant or refinement sequence is assumed. [[Mesh-Cell-Diameter]]
uses the maximum over vertex pairs and [[Mesh-Size]] maximizes it over cells.

For Lebesgue-almost every x in the closed cube there must exist exactly one index i with x in the ambient interior of Kᵢ.

## Source and scope

Verdict: PASS

The note identifies a project lemma and states the periodic restriction and
zero-dimensional extension explicitly. I checked Def. 7.1 (p. 75), Defs. 8.4
and 8.6 (pp. 91–92) and Def. 8.11 (p. 94). The book allows Lipschitz domains
and more general geometric maps. Matching concerns entire common faces at
codimension one. The local convention also tests lower-dimensional contacts
and integer translates. Reversing the ordered pair and negating the shift
gives the corresponding face on the other side. The note claims only this
local result, with no omission from its stated goal.

Here source denotes the local geometric claim reconstructed above. Standing
refers to its mesh conventions. The scope rulings use the project-lemma
and restricted-case provisions of plan.md section 7.

| Binder or hypothesis | Classification |
| --- | --- |
| d : ℕ, including zero | ruled (plan.md section 7, project lemmas) |
| T : Mesh d, periodic simplicial setting | ruled (plan.md section 7, restricted cases) |
| card, finite cell count | standing |
| vertex, d+1 coordinate vectors per cell | standing |
| affineIndependent for each vertex family | standing |
| cover, union exactly the closed cube | ruled (plan.md section 7, restricted cases) |
| interior_disjoint for every unequal pair | standing |
| conforming, all ordered pairs and shifts except identical unshifted cells, with a face subset for each | ruled (plan.md section 7, restricted cases) |
| x, almost everywhere under cube-restricted volume | source |
| i : Fin T.card, uniquely existential inside that quantifier | source |

## Note, challenge and implementation

The signatures agree in Challenges/NumericsBase/FiniteElements/MeshGeometry.lean
and lean/NumericsBase/FiniteElements/MeshGeometry.lean. In
lean/NumericsBase/Spec/FiniteElements/Mesh.lean, cell unfolds to the real
convex hull of the vertex range. Independence ensures full dimension here.
The finite product topology agrees with Euclidean topology. The shift adds
the integer vector coordinatewise, with the empty subset allowing no contact.

In Mesh.ae_existsUnique_mem_interior_cell, volume.restrict applies to the
coordinatewise closed Icc of mass one. The exceptional set can depend on T.
For d positive the facets lie in finitely many null hyperplanes. Remove these
for every cell. Cover gives membership, hence interior membership off those
frontiers. Disjoint interiors force equality of any two candidate indices.
Thus ∃! depends on T and x, exactly as required. In dimension zero the unique
point has mass one and lies in the sole interior.

For a concrete mesh take [0,1] with vertices 0 and 1. Its translates by ±1
touch at endpoints and other nonzero translates miss it. The midpoint is
interior and the endpoints realize distance one. In dimension zero a single
vertex covers the space and disjointness precludes another cell. Neither
example needs a shape bound. All terms have ordinary geometric meanings,
with no representative choice, derivatives, integrals or division in the target.
Support, duality, vector-valued compactness and weak L¹ extraction do not enter.
`mfg.py coherence` reported no warning for this statement or its dependencies.
Its two failures concern stale book and status editions.
