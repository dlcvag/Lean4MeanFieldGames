# Audit of Schauder-Fixed-Point (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 9.2.2, Theorem 3, printed p. 538; checked in the PDF)
X real Banach space; K ⊂ X compact and convex; A : K -> K continuous. Then A has a fixed point in K. (Nonemptiness of K is implicit.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X normed space over R (no completeness) | ruled | plan.md sec. 14 generalization of Banach to normed; my sketch: the proof (finite epsilon-nets in K, projections onto convex hulls of the nets, Brouwer on the finite-dimensional hull, subsequence limit in compact K) uses only compactness and convexity of K, never completeness of X; true (this is Schauder's theorem for compact convex sets in normed spaces) (decided by the owner, plan.md section 7 / section 14) |
| K, hK_ne : K.Nonempty | typing | source tacitly nonempty (empty K is a counterexample) |
| hK_compact, hK_convex | source | |
| A : X -> X, hA_cont : ContinuousOn A K, hA_maps : MapsTo A K K | typing | ambient extension of A : K -> K, equivalent for fixed points in K |

## Note against source
Conclusion exists u in K with A u = u: same. Nothing restricted; strictly more general in the space.

## Vacuity / junk values
Satisfiable (K = {0}, A = 0). No junk values.

## Mechanical warnings
None.

Verdict: PASS
