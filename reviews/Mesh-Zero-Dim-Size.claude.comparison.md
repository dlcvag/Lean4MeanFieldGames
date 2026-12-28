# Claude audit of Mesh-Zero-Dim-Size

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics: in dimension 0 every cell is a single point, so every cell diameter, and the mesh size h = max_K h_K, is 0.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| T : Mesh 0 | standing | conforming periodic simplicial mesh in dimension 0; its fields below |
| Mesh field card | standing | number of cells (equal to 1 by Mesh-Zero-Dim-Card) |
| Mesh field vertex | standing | the single vertex of each cell |
| Mesh field affineIndependent | standing | trivially true; not needed |
| Mesh field cover | standing | gives a nonempty index set of cells |
| Mesh field interior_disjoint | standing | not needed |
| Mesh field conforming | standing | not needed |

## Definitions used
`Mesh.diam T i = ⨆ ab : Fin 1 × Fin 1, euclideanNorm (T.vertex i ab.1 - T.vertex i ab.2)` and `Mesh.size T = ⨆ i, T.diam i`. In dimension 0 every vector of `Fin 0 → ℝ` is 0, so each difference is 0, its Euclidean norm √0 = 0, and each `iSup` is over a nonempty finite index type (Fin 1 × Fin 1; Fin T.card with T.card = 1), so the suprema are genuine maxima equal to 0.

## Proof sketch (project lemma, no printed source)
As above: every term in both suprema is 0 and the index sets are nonempty, so h = 0.

## Note against Lean (and challenge)
Lean: `theorem Mesh.size_eq_zero_of_zero (T : Mesh 0) : T.size = 0`. Same as the note. The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim.

## Junk values and vacuity
A real `iSup` over an empty type is 0 by convention, which would make the statement true for a junk reason. That is not the case here: `Fin T.card` is nonempty (T.card = 1), so the value 0 is the true maximum of the cell diameters. `Mesh 0` is inhabited, so the statement is not vacuous. The note's reading (the hypothesis 1 ≤ d of `Mesh.size_pos` is sharp) is correct.

## Remark (not affecting the verdict)
The Fidelity section still says "Blocked from the challenge", now out of date; the fingerprint does not cover it.

Verdict: PASS
