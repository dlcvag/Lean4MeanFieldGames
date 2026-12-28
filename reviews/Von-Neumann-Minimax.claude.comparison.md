# Audit of Von-Neumann-Minimax (claude)

## Premises from the source (Ekeland-Temam 1999, Ch. VI, Prop. 2.1 p. 171 and Remark 2.1 p. 174)
Standing (1.13)-(1.16): sets A, B nonempty closed convex (bounded in reflexive Banach spaces; in Remark 2.1, compact convex in separated TVS), L convex and lsc in the first variable, concave and usc in the second. Conclusion: L has a saddle point on A x B. (Also the classical von Neumann theorem: continuous convex-concave on compact convex sets.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| E, F real TVS, no Hausdorff | source | Remark 2.1 (separated); dropping the separation axiom is a harmless generalization (Mathlib proves it through Sion) |
| A, B nonempty convex compact (hA_ne, hA_conv, hA_comp, hB_ne, hB_conv, hB_comp) | source | Remark 2.1 |
| L : E -> F -> R | source | |
| hL_conv, hL_conc | source | convex in x, concave in y |
| hL_cont_x, hL_cont_y (separate continuity on A, B) | ruled | plan.md sec. 7, ruling of 22 Nov 2026 (stepping stone): the source assumes only lsc/usc; this statement assumes continuity, which is stronger. The statement itself names the restriction ("convex and continuous"), the Fidelity says what the source states and that continuity is stronger, and the statement is true (as is the classical von Neumann minimax theorem). It does not count as the source's result. (decided by the owner, plan.md section 7 / section 14) |

## Note against source
Conclusion matches: exists a in A, b in B with IsSaddlePointOn, which unfolds to L(a,y) <= L(a,b) <= L(x,b) for x in A, y in B (a in A, b in B, IsMinOn at a, IsMaxOn at b). The source's extremal-value identity (2.2) is not asserted; the note says so. The assumption of continuity rather than semicontinuity is a restriction of the source's Remark 2.1; honestly disclosed, with the proof idea (continuous implies lsc/usc, convex implies quasiconvex, then Sion).

## Vacuity / junk values
Satisfiable: A = B = {0}, L = 0. No junk values. The restricted hypotheses are genuinely satisfiable by continuous bilinear forms on compact convex sets.

## Mechanical warnings
None; Mathlib definitions only.

Verdict: PASS
