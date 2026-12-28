# Fidelity audit (claude): Mesh-Translated-Cell-Intersection-Convex-Hull

## Premises
No printed source (sources empty; note says "periodic adaptation" of Ern and Guermond Chapter 8, a face-matching property of conforming meshes). Compared against standard mathematics. Setting: T is a conforming periodic simplicial mesh of [0,1]^d (cells K_i = conv of d+1 affinely independent vertices, covering the cube, with pairwise disjoint interiors, and conforming across lattice translates). Claim: for all cells i, j and lattice vector k, K_i intersect (K_j + k) = conv of the vertices shared by K_i and K_j + k. This is the standard fact that in a conforming (face-to-face) simplicial mesh two simplices meet in a common sub-simplex spanned by common vertices.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | typing | dimension |
| T : Mesh d | standing | conforming periodic simplicial mesh; the theorem's real hypotheses are the fields below |
| Mesh field affineIndependent | standing | cells are nondegenerate simplices (the vertices of a simplex are its extreme points: used to identify S with shared vertices) |
| Mesh field cover | standing | cells cover the cube, standard definition; not needed for this claim |
| Mesh field interior_disjoint | standing | disjoint interiors of distinct cells, standard |
| Mesh field conforming | standing | the face-to-face condition itself, standard definition of a conforming mesh, in periodic form |
| i j : Fin T.card, k : Fin d -> Z | standing | arbitrary cells and lattice shift, universally quantified, as in the claim |

## Proof sketch (project lemma, no printed source)
If i = j and k = 0, both sides are K_i (the shared vertex set is all of them, whose hull is K_i). Otherwise let K = K_i and K' = K_j + k. Then K and K' have disjoint interiors: for i != j and k = 0 this is interior_disjoint; for k != 0 the interior of K is inside (0,1)^d and the interior of K' is inside (0,1)^d + k, disjoint. Because each simplex is the closure of its interior (affine independence gives nonempty interior), a point of K intersect K' cannot lie in the interior of either one, so K intersect K' = frontier K intersect frontier K', which by conforming equals conv(vertex_i of S) for a subset S, and (applying conforming to (j, i, -k) and shifting) also conv of a subset S' of the vertices of K'. The extreme points of conv of an affinely independent family are exactly the family, so the two vertex sets coincide and consist of common vertices of K and K'. Conversely a common vertex lies in K intersect K' = conv(S) and is an extreme point of K, hence in S. So the vertex set is exactly the shared vertex set, proving equality. The Lean proof (proof checked) follows this route per the note.

## Note against Lean
Lean: T.cell i intersect (shift k '' T.cell j) = convexHull R (range (T.vertex i) intersect (shift k '' range (T.vertex j))). Same as the note. Shared vertices are computed as set intersection of the vertex sets in R^d (vertices that coincide as points), which is the right notion for a periodic mesh. The shift is a genuine translation, no junk. Quantifiers: universal in i, j, k, with no constants. Not a weak target: both inclusions and all cases (including empty intersection, giving convexHull of empty = empty) are covered. Vacuity: the Mesh structure is satisfiable (for d = 0 the point mesh with one cell; for d = 1 the partition of [0,1] into intervals, and the periodic gluing by shifts 1) so the theorem is not vacuous.

Verdict: PASS
