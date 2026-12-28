# Fidelity audit (claude, claude-audit-2): Mesh-Cell

## Premises (from the source, before the Lean)

No printed theorem; the note is a definition with sources empty in the front matter, and its Fidelity cites Ern and Guermond 2021 (Finite Elements I, in literature/books/foundations, text read). Definition 7.1 (p. 75): a simplex in R^d is the convex hull of d+1 points z_0,...,z_d with z_1-z_0,...,z_d-z_0 linearly independent; it is closed, and the z_i are its vertices. Definition 8.4 (p. 91): a mesh of D is a finite collection of closed cells whose interiors are nonempty, mutually disjoint, and cover D. Definition 8.6: the mesh is simplicial when every cell is a simplex. The i-th cell K_i of a simplicial mesh is therefore the closed simplex spanned by the vertices of cell i. The cell of a periodic mesh (see the Periodic-Simplicial-Mesh audit) is the same object.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number | source | Dimension of the ambient space R^d |
| T : Mesh d | source | The (periodic) simplicial mesh of the note Periodic-Simplicial-Mesh |
| i : Fin T.card | source | A cell index of the finite collection of cells (Def. 8.4) |

## Definition verdicts

- Body: cell i = simplexHull (vertex i) = convexHull of the range of the d+1 vertices, the closed simplex of Definition 7.1. Matches.
- Carrier: Set of coordinate space Fin d to R, the closed cell in R^d.
- Representatives and choices: none; no junk value (Fin T.card indexes exactly the cells, and affine independence of the vertices is a field of Mesh, so the hull is a genuine d-simplex).
- Characterizes the source's meaning: yes; K_i is by definition the hull of the vertices of cell i.

## Vacuity and junk values

Defined for every valid index; the structure is inhabited in every dimension (d = 0: one point; d = 1: [0,1]; general d: Kuhn triangulation, which is periodic face to face). No fderiv, integral or division; no argument-free Prop.

Verdict: PASS
