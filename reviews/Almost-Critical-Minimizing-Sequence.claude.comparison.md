# Audit of Almost-Critical-Minimizing-Sequence (claude)

## Premises from the source (Ekeland-Temam 1999, Ch. I, Cor. 6.1, p. 30)
V Banach; F : V -> R lower semicontinuous, bounded below, Gateaux differentiable (Def 5.2: right directional limits equal <F'(u),v> with F'(u) in V*). Conclusion: for each epsilon there is u_eps near an eps-minimizer with ||F'(u_eps)|| <= sqrt(eps); consequently a minimizing sequence u_n with F(u_n) -> inf F and F'(u_n) -> 0 in V*.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| E, NormedAddCommGroup, NormedSpace R, CompleteSpace | source | real Banach space |
| f : E -> R | source | the functional |
| f' : E -> StrongDual R E | source | Gateaux derivative as continuous linear functional |
| hlsc : LowerSemicontinuous f | source | l.s.c. |
| hbdd : BddBelow (range f) | source | bounded below |
| hderiv : forall x v, HasDerivAt (t -> f(x+tv)) (f' x v) 0 | source | Gateaux differentiability; two-sided derivative equivalent to the right-limit condition (apply to v and -v, linearity of f'(x)) |

## Note against source
Lean concludes only the sequence statement (the book's corollary also gives proximity to a prescribed eps-minimizer); this is the standard consequence stated in the corollary's "minimizing sequence" formulation (6.14)-(6.17), not a weakening of the headline claim, and the note says so. No extra hypothesis (no continuity of f', no Frechet differentiability).

## Vacuity / junk
Hypotheses satisfiable: f = 0, f' = 0 on any Banach space (e.g. R). Infimum sInf (range f) is a genuine real inf, with range nonempty (E has 0) and bounded below, so no junk sInf; ||f' u_n|| is a real operator norm. HasDerivAt is the genuine two-sided derivative (no fderiv default). Not a weak target: it is the exact existence of a sequence with both convergences.

## Theorem checks
No constants. The sequence is existentially quantified, as in the source.

## Mechanical warnings
None.

Verdict: PASS
