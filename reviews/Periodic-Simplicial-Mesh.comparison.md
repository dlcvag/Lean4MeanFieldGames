# Fidelity comparison: Periodic-Simplicial-Mesh

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: literature/books/foundations/ErnGuermond2021.pdf, Chapter 8, Definitions 8.4, 8.6, 8.11, printed pp. 91-94 (and reference-cell construction in 8.1). For a Lipschitz domain D in R^d a mesh is a finite collection of closed cells whose nonempty Lipschitz interiors are pairwise disjoint and whose union is the closure of D. An affine simplicial mesh uses invertible affine maps of a d-simplex. Matching requires an interface to be an entire face of both cells. To specialize to the periodic cube one must impose compatible opposite-face identifications, equivalently conformity of translated cells. Enumerating cells/vertices should not change the underlying geometric mesh. The source has no arbitrary collapsed-cell or uncovered-region fallback.

Verdict: PASS

The six-field structure faithfully describes an enumerated, nondegenerate, conforming periodic affine triangulation of the cube. The apparently one-sided face clause is symmetric because it is universally quantified.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: concrete periodic geometry, with harmless d=0 extension checked below. |
| Mesh.card : ℕ | source | Finite collection of cells, enumerated. |
| Mesh.vertex | source | d+1 vertices for each affine simplex. |
| Mesh.affineIndependent | source | Nondegenerate affine simplex/invertible reference-cell map. |
| Mesh.cover | source | Exact coverage of the closed domain, specialized to the cube. |
| Mesh.interior_disjoint | source | Pairwise disjoint interiors from Definition 8.4. |
| Mesh.conforming | ruled | plan.md section 14: concrete periodic version of matching, all integer translates checked below. |
| i in affineIndependent | source | Every cell. |
| i in cover | source | Union over every cell. |
| i in interior_disjoint | source | First cell. |
| j in interior_disjoint | source | Second cell. |
| i≠j in interior_disjoint | source | Only distinct cells. |
| i in conforming | source | First cell. |
| j in conforming | source | Second cell. |
| k : Fin d → ℤ in conforming | standing | All lattice translates implementing periodicity. |
| i≠j ∨ k≠0 | standing | Exclude comparing a cell with itself without translation. |
| S : Set (Fin (d+1)) | source | Witness of a face as convex hull of a subset of vertices; empty subset permitted. |
| cell index for vertex | typing | Fin card enumerates the finite collection. |
| vertex index for vertex | typing | Fin (d+1) enumerates vertices. |
| coordinate index for vertex | typing | Fin d coordinates in R^d. |
| Mesh.mk: d and all six fields | typing | Constructor introduces exactly the fields accounted for individually above; no extra premise. |
| Mesh.card: implicit d, mesh T | typing | Projection from the bundled data. |
| Mesh.vertex: implicit d, mesh T | typing | Projection of the vertex family; indexed arguments above. |
| simplexHull: d and vertex family v | typing | Transparent convexHull of range v. |
| shift: d, lattice k, point x | standing | x↦x+k, the canonical integer translation. |

## Source → note → Lean

Read `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:59` through the entire structure and the `simplexHull` and `shift` definitions. The note describes each field exactly. `Mesh.mk` is the constructor with those six fields, `Mesh.card` and `Mesh.vertex` are projections; neither manufactures a geometry or inserts a hidden theorem. `simplexHull v = convexHull ℝ (range v)`, and `shift k x = x+(k:ℝ^d)`.

Ern–Guermond Definitions 8.4/8.6 give finite nonoverlapping exact-cover affine simplices. Definition 8.11 gives matching interfaces. The note explicitly adapts this to the periodic cube rather than claiming that the book prints this Lean structure. The bibliographic entry is still proposed and `sources: []` is a metadata limitation, but the local cited book is present and its definition was checked.

## Independent geometric check

Affine independence of d+1 vertices in R^d gives a full-dimensional compact closed simplex with nonempty Lipschitz interior. Cover implies every cell and vertex lies in [0,1]^d. For k=0 and distinct cells, disjoint interiors imply their intersection lies in both frontiers: if a common point were interior to one full-dimensional convex cell, nearby interior points of the other would overlap it. For k≠0, cube containment and disjoint interiors of distinct lattice cubes give the same fact for translated cells. Thus using frontier intersection instead of whole-cell intersection does not lose a contact.

The clause is phrased as a face of cell i only. Apply it again to (j,i,-k), then translate by k: the identical intersection is also a face of shifted cell j. Empty intersections are allowed with S=∅. This verifies face-to-face matching on both sides, including opposite boundaries. It neither allows hanging nodes nor silently allows degenerate simplices. This is the concrete periodic setting permitted by plan.md section 14; it is not a shape-regularity or angle condition.

## Separate definition verdicts

- Body: PASS. Coverage, nondegeneracy, disjointness and periodic matching have their intended meanings.
- Carrier/type: PASS. `Fin d → ℝ` is finite-dimensional coordinate space. Its sup-norm topology gives the same interiors/frontiers as Euclidean topology; no metric diameter is asserted here.
- Independence of representatives: PASS. Vertex permutations and cell reindexings preserve all geometric conditions. This is an enumerated structure, not a quotient claiming definitional equality under reindexing. Its periodic conditions use all lattice shifts, not a selected representative.
- Characterization: PASS. The preceding symmetry/contact argument gives actual geometric conformity, not merely a necessary consistency condition. Conversely a face-to-face periodic triangulation supplies the fields by enumerating its cells and vertices.
- Arbitrary choice/junk: PASS. No `Classical.choose`, division, integral or derivative is used in the body. Classical decidability in the surrounding section does not choose mesh cells or coordinates.

## Inhabitation, boundary cases, readability

For d=0 the ambient space is a point; take one vertex and one cell. All nontrivial translate/distinct-cell obligations are empty and cover holds. For d=1 take the single interval [0,1]: translations ±1 meet in one endpoint, other nonzero translations do not meet. In higher dimensions the standard coordinate-order (Kuhn) triangulation extended by lattice translations gives conforming faces. Cover forbids card=0 even at d=0; affine independence and interior disjointness forbid duplicate cells. No theorem constants occur. The six geometric requirements are readable. The compact-support, L∞ duality, vector-valued completeness and L1 compactness traps do not apply.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` (without `--write`) reported 989 notes, 0 problems, five unrelated proved/open-task warnings and an aggregate 388 unnoted-upstream-declarations notice. It printed no target-specific warning or nullary-Prop warning for this statement. The relevant project definitions were read directly. No other audit or seeded fixture was read; no build, audit-recording command or Git mutation was run.
