# Claude audit of Slater-Iff-Polar-Cone-Anticoercivity

## Premises (source first)
Ekeland-Temam Lemma VI.4.4: Y real normed space, C closed convex cone, C* = {p* in Y* : p*(y) >= 0 on C}, B(u0) in Y. Slater's condition -B(u0) in int C holds iff p*(B(u0)) -> -infty as ||p*|| -> infty in C*.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| V type, u0 : V, B : V -> Y | source |  |
| Y NormedAddCommGroup, NormedSpace R Y | source |  |
| C : Set Y | source |  |
| hC_ne : C.Nonempty | typing | a cone from the source is nonempty; makes C* well behaved |
| hC_closed | source |  |
| hC_conv | source |  |
| hC_cone (t y in C for t >= 0, y in C) | source |  |
| pStar ranges over StrongDual R Y (norm = dual norm), C* = polar | source |  |

## Own truth check
(=>) If the ball of radius r about -B(u0) lies in C then for p* in C*, p*(-B u0 - w) >= 0 for ||w||<=r/2 gives p*(B u0) <= -(r/2)||p*||, which tends to -infty. (<=) Suppose -B u0 not in int C. If C = Y then interior is Y, contradiction; so C proper, and then C* has a nonzero element (Hahn-Banach), the filter comap norm atTop inf principal C* is nontrivial. If -B u0 not in C, separate it from C: some p in C*, ||p||=1, p(-B u0) < 0, scalings t p give p(B u0)*t -> +infty, no tendsto to atBot. If -B u0 in C is a boundary point, a supporting functional p in C* of norm 1 has p(-B u0) <= 0, hence = 0 with the cone inequality, so t p(B u0)=0 does not tend to -infty. Hence Tendsto fails; the equivalence is true. When C* = {0} (C=Y) the filter is bottom and both sides hold. Cases covered by Lean's filter formulation, matching the source's "as ||p*|| -> infinity in C*".

## Vacuity / junk
Filter formulation is faithful; no division or integrals. The degenerate case C = Y is handled consistently (both true). Nonempty/convex/closed hypotheses are satisfiable (e.g. a half-space, a closed orthant).

## Weak targets
Genuine biconditional.

Verdict: PASS
