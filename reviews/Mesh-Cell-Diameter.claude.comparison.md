# Fidelity audit (claude): Mesh-Cell-Diameter

## Premises
No printed source is used for the statement (sources empty; the note names Ern and Guermond 2021 as background only). Compared against standard mathematics: the diameter of a closed simplex K = conv(v_0, ..., v_d) in R^d with the Euclidean norm is the maximum Euclidean distance between two vertices, because the distance function from a fixed point is convex, hence maximized at an extreme point, and twice so. The mesh T is a conforming periodic simplicial mesh of [0,1]^d as in the Periodic-Simplicial-Mesh note; cell i has vertices vertex i a.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | typing | dimension |
| T : Mesh d (bundle) | standing | the mesh of the surrounding framework; the definition uses only T.vertex |
| Mesh field card, vertex | standing | the data of the mesh (number of cells and d+1 vertices per cell), audited with the mesh note |
| Mesh field affineIndependent | standing | nondegenerate simplex cells, standard simplicial mesh assumption; not used by the definition |
| Mesh field cover | standing | cells cover the unit cube, standard; not used by the definition |
| Mesh field interior_disjoint | standing | cells have disjoint interiors, standard; not used by the definition |
| Mesh field conforming | standing | periodic face-to-face conformity, standard; not used by the definition |
| i : Fin T.card | standing | the cell index |

## Note against Lean
Lean: Mesh.diam T i := iSup over pairs (a,b) in Fin (d+1) x Fin (d+1) of euclideanNorm(T.vertex i a - T.vertex i b), where euclideanNorm p = sqrt(dotProduct p p), the genuine Euclidean norm on Fin d -> R (distinct from the sup norm that Mathlib puts on that type; the Spec file says so). The index set is finite and nonempty for all d, so the iSup of reals is a true maximum (BddAbove holds) and the real-valued iSup junk value 0 for unbounded or empty families never arises. The note's statement agrees: sup over vertex pairs of the Euclidean distance, equal to the Euclidean diameter of the cell by the extreme point argument (the note says it is proved in Mesh.euclideanNorm_sub_le_diam).

## Definition verdicts
Body: correct. Carrier: R. Representatives: depends only on the vertex tuple, and a cell is its vertex set hull; reordering vertices does not change it. Characterizes the cell diameter: yes by the convexity argument above. No arbitrary choice. d = 0: one vertex pair of the single point, diameter 0, correct.

Verdict: PASS
