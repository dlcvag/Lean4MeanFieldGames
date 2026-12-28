# Claude audit of Saddle-Point-Iff-Primal-Dual-Optimal

## Premises (source first)
Ekeland-Temam Ch. VI Def 1.1 / Prop 1.2: L : A x B -> R on arbitrary sets; (a,b) in A x B is a saddle point iff L(a,y) <= L(a,b) <= L(x,b) for all x in A, y in B, iff sup_y L(a,y) = inf_x sup_y L = ... i.e. the primal value attained at a, the dual value attained at b, and inf sup = sup inf. Quantification: fixed feasible pair a in A, b in B.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| E, F types, A : Set E, B : Set F | source |  |
| L : E -> F -> beta | source |  |
| beta with CompleteLinearOrder | ruled | plan.md section 14 generalization of real payoff; own sketch below |
| ha : a in A | source |  |
| hb : b in B | source |  |

## Own proof sketch for the generalization
(=>) From L(a,y) <= L(a,b) <= L(x,b) (Mathlib's IsSaddlePointOn is L a y <= L x b; with a in A, b in B it gives these two chains by specialising x=a, y=b): sup_y L(a,y) <= L(a,b) <= sup_y L(a,y) since b in B, so sup_y L(a,y)=L(a,b), and likewise inf_x L(x,b)=L(a,b). For every x sup_y L(x,y) >= L(x,b) >= L(a,b) so inf_x sup_y L >= L(a,b), and <= sup_y L(a,y) = L(a,b); likewise sup_y inf_x L = L(a,b). So all three equalities hold. (<=) Let v be the common value: L(a,y) <= sup_y L(a,y) = inf_x sup_y = sup_y inf_x = inf_x L(x,b) <= L(x,b). Only the lattice completeness and linear order (to compare) are used; no arithmetic. So it is true in every complete linear order, including EReal and ENNReal, where the real case's unbounded sup/inf lives; the real line alone is not complete, but the source's real-valued case with bounded data embeds via EReal.

## Source against note / Lean
The three equalities are the three the note lists, conjoined with correct associations; iff with Mathlib's saddle predicate, which matches the printed inequalities given membership. Nothing lost.

## Vacuity / junk
sSup/sInf over empty sets are not an issue because a in A, b in B make the sets nonempty. No junk.

## Weak targets
Full equivalence, not a lemma.

Verdict: PASS
