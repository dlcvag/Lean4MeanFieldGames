# Fidelity audit (claude, claude-audit-2): Periodic-Simplicial-Mesh

## Premises (from the source, before the Lean)

Sources: none in the front matter; the Fidelity section cites Ern and Guermond 2021 (text read). Definition 7.1: a simplex is the convex hull of d+1 points with z_i - z_0 linearly independent (equivalently affinely independent vertices). Definition 8.4: a mesh of D is a finite collection of closed cells whose interiors are nonempty, mutually disjoint, and cover D exactly. Definition 8.6: simplicial when every cell is a simplex. Definition 8.11: matching if whenever the intersection K cap K' of two cells is a (d-1)-manifold it is an entire face of each. The book has no periodic meshes and no all-dimension face-to-face condition. The note says plainly that it adapts these to the periodic unit cube [0,1]^d (the torus), expressing periodic matching through integer lattice translates. So this is a project-adapted definition; the audit checks that the structure is the intended object: a face-to-face (conforming) simplicial mesh of the unit cube, matched across opposite cube faces.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number | source | Dimension of the cube [0,1]^d |
| card : Nat | typing | The number of cells; a finite index set Fin card of cells (Def 8.4 finite collection) |
| vertex : Fin card to Fin (d+1) to Fin d to Real | source | The d+1 vertices of each cell (Def 7.1) |
| affineIndependent | source | Vertices affinely independent, equivalent to linear independence of z_i - z_0 (Def 7.1); gives nonempty interior |
| cover: union of closed simplices equals Icc 0 1 | source | Cells cover D exactly, D = [0,1]^d (Def 8.4 (ii)) |
| interior_disjoint: i not equal j implies interiors disjoint | source | Def 8.4 (i), mutual disjointness; nonemptiness follows from affine independence |
| conforming: for all i, j, k with i not equal j or k nonzero, frontier of K_i meets frontier of (K_j + k) in the hull of a subset of vertices of K_i | standing | The standard face-to-face (no hanging nodes) convention of conforming simplicial meshes, strictly stronger than Def 8.11 (which only constrains (d-1)-dimensional intersections), and its periodic version across opposite cube faces; the note's phrase "adapts" and "periodic face-to-face conformity" says this; it is what the continuous P1 spaces need |

## Definition verdicts

- Body: all fields as in the table. The conformity condition equals K_i cap (K_j + k) because for these pairs the intersection lies in both frontiers (i not equal j: interiors disjoint, and a point interior to K_i that lies in the closure of the interior of K_j would put interior points of K_i in the interior of K_j; k nonzero: the interior of K_i is inside (0,1)^d, which misses [0,1]^d + k). The symmetric instance (j, i, -k) shows the same set is also the hull of a subset of the vertices of K_j shifted, so it is a common face of both (empty allowed, S empty gives the empty hull). This is the usual face-to-face matching, including across periodic faces.
- Carrier: a structure with finite cells; the labelling of cells and vertices (a numbered family) is a representation choice, not a mathematical difference, and the note makes no uniqueness claim.
- Dimension 0: cover forces the single cell (interior of the whole point space is not disjoint from itself), conformity vacuous (no nonzero k on the empty index type); consistent with the note's claim.
- Arbitrary choices: none; no Classical.choose; the existential S inside conforming is a field of the structure, not a choice in a definition.
- Characterizes the intended object: yes, a conforming simplicial triangulation of the torus R^d / Z^d with a fundamental domain [0,1]^d; inhabited by the Kuhn triangulation (periodic face to face).

## Vacuity and junk values

Inhabited in every dimension, as the note says (the Kuhn triangulation: d! simplices, each with vertices given by permutation paths from 0 to (1,...,1); it is a simplicial complex and induces matching triangulations on opposite faces). No fderiv, integral or division; frontier and interior are topological notions with no junk. No argument-free Prop.

## Remarks

The note's Fidelity says it "adapts" the conforming mesh definition; the all-codimension face-to-face and periodic parts have no printed counterpart in the source, which the note acknowledges, and I judge the definition to be the intended standard notion. The strengthening over Definition 8.11 restricts the class of meshes and weakens no claim (any use only needs the stronger property).

Verdict: PASS
