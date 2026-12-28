# Audit of Sion-Minimax (claude)

## Premises from the source (Sion 1958, Cor. 3.3 / Thm 3.4, p. 174)
M, N convex subsets of linear topological spaces, one of them compact; f real-valued on M x N, f(x,.) upper semicontinuous and quasi-concave on N for each x in M, f(.,y) lower semicontinuous and quasi-convex on M for each y in N. Then sup_y inf_x f = inf_x sup_y f (the compact side attains). Spaces are tacitly nonempty.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| E, F real topological vector spaces (TopologicalSpace, AddCommGroup, Module R, IsTopologicalAddGroup, ContinuousSMul) | source | "linear topological space"; no separation required (more general, true since Sion's proof needs none; Mathlib's Sion.minimax' proves it) |
| A : Set E, hA_comp, hA_conv | source | compact convex side |
| hA_ne : A.Nonempty | typing | needed for the minimizing side to make sense; source spaces are nonempty |
| B : Set F, hB_conv | source | convex set; empty B allowed (both sides = -inf in EReal), a harmless extension that is true |
| the compact side is the minimizing side A | ruled | plan.md sec. 14 symmetry: the roles of the two sides are exchanged by L -> -L, so fixing the compact side as the inf side loses nothing; note says so (decided by the owner, plan.md section 7 / section 14) |
| L : E -> F -> R | source | f |
| hL_lsc, hL_qconv (y in B, on A) | source | lsc and quasiconvex in x |
| hL_usc, hL_qconc (x in A, on B) | source | usc and quasiconcave in y |

## Note against source
Conclusion is equality of inf-sup and sup-inf in EReal, with L coerced; strict superset of the real statement (infinite values allowed). Source's compact-either-side case reduces to this by L -> -L and exchanging roles (-L satisfies the swapped hypotheses). No extra hypothesis, no loss.

## Vacuity / junk values
Hypotheses satisfiable (A = {0}, B = univ, L = 0). EReal infima/suprema over sets are genuine with correct empty conventions; no fderiv, integral or division. Not a weak target: it is Sion's equality of values.

## Mechanical warnings
None; all definitions come from Mathlib.

Verdict: PASS
