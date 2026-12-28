# Claude audit of Mesh-Zero-Dim-Card

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics: in dimension 0 the cube [0,1]^0 is one point, and a mesh of it with cells of disjoint interiors has exactly one cell.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| T : Mesh 0 | standing | conforming periodic simplicial mesh in dimension 0; its fields below |
| Mesh field card | standing | number of cells |
| Mesh field vertex | standing | the single vertex of each 0-simplex |
| Mesh field affineIndependent | standing | trivially true for one point |
| Mesh field cover | standing | gives card ≥ 1 |
| Mesh field interior_disjoint | standing | gives card ≤ 1 |
| Mesh field conforming | standing | vacuous here except for i ≠ j; not needed |

## Proof sketch (project lemma, no printed source)
`Fin 0 → ℝ` is a one-point space. Each cell is the convex hull of one point, i.e. that point, i.e. the whole space. In a one-point topological space the whole space is open, so the interior of each cell is the whole (nonempty) space. If card ≥ 2, two distinct cells would have equal nonempty interiors, contradicting `interior_disjoint`; so card ≤ 1. By `cover` (the union equals `Icc 0 1`, nonempty), card ≥ 1. Hence card = 1.

## Note against Lean (and challenge)
Lean: `theorem Mesh.card_eq_one_of_zero (T : Mesh 0) : T.card = 1`. Same as the note. The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim.

## Junk values and vacuity
No derivatives, integrals or divisions. The interior computation is the genuine topology of a one-point space, not a junk value. `Mesh 0` is inhabited (card = 1, the unique point; `conforming` only quantifies over k : Fin 0 → ℤ, which is 0, with i ≠ j impossible), so the statement is not vacuous.

## Remark (not affecting the verdict)
The Fidelity section still says "Blocked from the challenge", now out of date; the fingerprint does not cover it.

Verdict: PASS
