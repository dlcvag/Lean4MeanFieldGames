# Fidelity audit (claude, claude-audit-2): Mesh-Size

## Premises (from the source, before the Lean)

Ern and Guermond 2021 (text read), Chapter 8, after Definition 8.4 (printed p. 92): h := max over K in T_h of h_K, with h_K := diam(K) := max over x1, x2 in K of the Euclidean norm of x1 - x2, is called the meshsize. The cell diameter is the one of Chapter 11 (Figure 11.1, p. 124), the same quantity. (The note cites Chapter 11; the definition of h itself is on p. 92 of Chapter 8. This is a citation slip only.) For a simplex the diameter equals the maximum Euclidean distance between two vertices, since the distance function is convex and so is maximized at extreme points.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number | source | Dimension |
| T : Mesh d | source | The (periodic) simplicial mesh |
| cell diameters Mesh.diam i for i in Fin T.card | source | h_K = diam(K), here realized as the maximum Euclidean vertex distance, equal to the diameter of the simplex |

## Definition verdicts

- Body: Mesh.size T = supremum over cells i of Mesh.diam T i, where Mesh.diam is the iSup over the finite set of vertex pairs of the Euclidean norm of the difference. Matches h = max_K h_K.
- Carrier: a real number.
- Junk: iSup of a real function on a finite nonempty index set is a genuine maximum. Fin T.card is nonempty because the cells cover [0,1]^d which is nonempty (the note's Mesh.one_le_card), and Fin (d+1) x Fin (d+1) is nonempty and finite. The conditionally complete real iSup on an empty or unbounded index would be 0, but neither occurs.
- Euclidean norm: the definition uses euclideanNorm, not Mathlib's sup norm on Fin d to R, as the source requires (the Spec file says so explicitly).
- Representatives and arbitrary choices: none.
- Characterizes: yes, it is the source's meshsize (diameters via vertices are the true diameters of simplices).

## Vacuity

Defined and positive for every mesh. No argument-free Prop; no fderiv, integral or division.

Verdict: PASS
