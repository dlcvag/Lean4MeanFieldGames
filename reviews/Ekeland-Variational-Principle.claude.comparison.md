# Audit of Ekeland-Variational-Principle (claude)

## Premises from the source (Ekeland-Temam 1999, Ch. I, Thm 6.1, pp. 29-30)
V complete (Banach) space with F : V -> R ∪ {+inf}, l.s.c., bounded below, not identically +inf. For every eps>0, lambda>0 and u with F(u) <= inf F + eps there is v with F(v) <= F(u), ||u-v|| <= lambda, F(w) > F(v) - (eps/lambda)||w-v|| for all w ≠ v. (Same in complete metric spaces, Ekeland 1974.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X, MetricSpace, CompleteSpace | ruled | plan.md sec. 14 generalization: Banach -> complete metric space; the theorem is Ekeland's original (1974) in complete metric spaces and the proof (Cauchy sequence of nested sets) uses only the metric; true (decided by the owner, plan.md section 7 / section 14) |
| f : X -> EReal | source | values in R ∪ {±inf}, excluded -inf by properness |
| hf : IsProper f | source | not identically +inf and never -inf |
| hlsc | source | l.s.c. |
| hbdd : exists m, m <= f x | source | bounded below |
| eps, hε : 0 < ε | source | |
| u, hu : f u <= inf f + eps | source | approximate minimizer |
| lambda fixed to 1 | ruled | plan.md sec. 14 / equivalence: general lambda follows by applying the statement to the complete metric space (X, d/lambda): d'(u,v)<=1 gives d<=lambda and eps d' = (eps/lambda) d; so lambda=1 loses nothing in the class of complete metric spaces (decided by the owner, plan.md section 7 / section 14) |

## Note against source
Conclusions: f v <= f u; dist u v <= 1; f v + eps*dist u v <= f u (combined descent, in the book's proof, strictly stronger than the first two); and f v < f w + eps*dist v w for w ≠ v, which is the book's strict-minimality/singleton-cone formulation. Coercion of eps*dist into EReal is exact (finite reals), so no junk. f u is finite (properness, lower bound, hu), so the EReal arithmetic is meaningful. Note's statement matches Lean.

## Vacuity / junk
Hypotheses satisfiable (f = 0 on a point or R). The inf is an EReal iInf over the nonempty (nonempty needed? if X empty, no u exists, so vacuous but fine) space. No integral/fderiv/division junk. No convexity needed or assumed.

## Theorem checks
No constants; v existential as in the source.

## Mechanical warnings
IsProper is a predicate with the function as argument, not a fixed claim. None.

Verdict: PASS
