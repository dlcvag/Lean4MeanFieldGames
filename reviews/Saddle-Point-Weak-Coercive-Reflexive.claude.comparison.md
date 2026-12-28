# Fidelity audit (claude): Saddle-Point-Weak-Coercive-Reflexive

## Premises from the source
Ekeland and Temam 1999, Chapter VI, section 2.2, Proposition 2.4 (printed pp. 176-177; I read the pages). Standing assumptions (1.13)-(1.16) of section 1: V and Z reflexive (Banach) spaces, A subset V and B subset Z nonempty closed convex, L : A x B -> R with u -> L(u,p) convex lsc for each p in B and p -> L(u,p) concave usc for each u in A. Proposition 2.4 adds (2.36): A bounded, or there is p0 in B with lim_{norm u -> infinity, u in A} L(u,p0) = +infinity; and (2.37): B bounded, or lim_{norm p -> infinity, p in B} inf_{u in A} L(u,p) = -infinity. Conclusion: L has a saddle point on A x B. (The proof also gives (2.38)-(2.39): Min Sup = Max Inf, with the value equal to the saddle value by Proposition 1.2.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| V, Z real normed spaces with surjective inclusion into the double dual (reflexive) | source | V and Z reflexive; a normed space with surjective canonical map to its bidual is complete, so it is a reflexive Banach space as in the source |
| A subset V and B subset Z nonempty, closed, convex | source | (1.13)-(1.14) |
| L : V -> Z -> R (only values on A x B matter) | typing | the source's L is defined on A x B; Lean uses total functions, hypotheses restrict to A and B |
| hL_conv, hL_lsc: for p in B, u -> L(u,p) convex and lsc on A | source | (1.15) |
| hL_conc, hL_usc: for u in A, p -> L(u,p) concave and usc on B | source | (1.16) |
| hcoer_u: A bounded or exists p0 in B with L(u,p0) > M for norm u > R (for every M) | source | (2.36), the statement of lim = +infinity |
| hcoer_p: B bounded or for every M there is R with inf_{u in A} L(u,p) < M when p in B, norm p > R (EReal infimum) | source | (2.37), the statement of lim inf_u L(u,p) = -infinity as norm p -> infinity |

## Note against source and Lean
Lean conclusion: exists u_bar in A, p_bar in B such that IsSaddlePointOn A B L u_bar p_bar (Mathlib: for all x in A, y in B, L u_bar y <= L x p_bar, which with x = u_bar, y = p_bar gives the usual L(u_bar,p) <= L(u_bar,p_bar) <= L(u,p_bar)), together with L u_bar p_bar = inf_u sup_p L = sup_p inf_u L in EReal. The equalities are part of the source's result (Prop 1.2 as invoked in the proof, and (2.38)-(2.39)), so the conclusion is at least what the source states. The infimal condition on the dual is exactly (2.37) written with explicit epsilon-R quantifiers and an EReal infimum so that the value -infinity of the infimum (which can occur: L need not be bounded below on A) is allowed, as the source's lim = -infinity allows. The coercivity hypothesis with epsilon-R quantifiers is equivalent to the limit statements. Constants R depend on M (and for the first condition on A only, with p0 fixed), as the limit definition. No hypothesis is added beyond the source and none dropped.

## Junk values
All sup and inf in the conclusion and in hcoer_p are taken in EReal (iInf over A of coercions of reals), so no junk default of real iInf/iSup. The real value L u_bar p_bar is a genuine real number. Vacuity: satisfiable (e.g. A = B = {0} bounded, any L).

## Weak target
This is the full Proposition 2.4 (both alternatives in each coercivity condition), not a special case.

Verdict: PASS
