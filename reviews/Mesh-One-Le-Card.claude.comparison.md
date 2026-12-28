# Claude audit of Mesh-One-Le-Card

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics: a simplicial mesh of the nonempty cube [0,1]^d has at least one cell.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : ℕ | typing | dimension, every d ≥ 0 |
| T : Mesh d | standing | conforming periodic simplicial mesh of [0,1]^d (Periodic-Simplicial-Mesh); its fields below |
| Mesh field card | standing | number of cells |
| Mesh field vertex | standing | the d + 1 vertices of each cell |
| Mesh field affineIndependent | standing | cells are nondegenerate simplices; not used here |
| Mesh field cover | standing | the cells cover [0,1]^d; the only field the claim needs |
| Mesh field interior_disjoint | standing | distinct cells have disjoint interiors; not used here |
| Mesh field conforming | standing | periodic face-to-face conformity; not used here |

## Proof sketch (project lemma, no printed source)
If card = 0, the union over `Fin 0` is empty, but by `cover` it equals `Icc 0 1`, which contains 0 (0 ≤ 1 coordinatewise), so is nonempty. Contradiction; hence 1 ≤ card. Holds for every d, including d = 0 where `Icc 0 1` is the single point of `Fin 0 → ℝ`.

## Note against Lean (and challenge)
Lean: `theorem Mesh.one_le_card {d : ℕ} (T : Mesh d) : 1 ≤ T.card`. Same as the note. The challenge `Challenges.NumericsBase.FiniteElements.MeshGeometry` states it verbatim, importing only Mathlib and `NumericsBase.Spec.FiniteElements.Mesh`.

## Junk values and vacuity
No derivatives, integrals or divisions. `Mesh d` is inhabited: for d = 0 by the one-point mesh, for d = 1 by the single cell [0,1] (the frontier conditions hold: {0,1} ∩ {k, k+1} is a vertex or empty). The note's "Why it matters" (suprema over `Fin T.card` are not over an empty index set) is accurate.

## Remark (not affecting the verdict)
The Fidelity section still says the note is "Blocked from the challenge", which is now out of date; the fingerprint does not cover it.

Verdict: PASS
