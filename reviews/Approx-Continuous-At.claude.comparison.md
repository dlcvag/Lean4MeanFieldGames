# Audit of Approx-Continuous-At (claude)

## Premises from the source (Evans-Gariepy 2015, Def. 1.27 p. 56 and Def. 1.29 p. 58; read in the PDF)
Def 1.27: l in R^m is the approximate limit of f : R^n -> R^m as y -> x if for each eps > 0, lim_{r->0} L^n(B(x,r) ∩ {|f - l| >= eps}) / L^n(B(x,r)) = 0. Def 1.29: f is approximately continuous at x if ap lim_{y->x} f(y) = f(x). (E-G's B(x,r) is the closed ball and L^n is outer measure.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| n, m : N | typing | dimensions (0 allowed) |
| f : EuclideanSpace R (Fin n) -> EuclideanSpace R (Fin m) | source | f : R^n -> R^m |
| x | source | the point |

## Definition verdicts
Body: ApproxContinuousAt f x := HasApproxLimit f x (f x), and HasApproxLimit f x l := forall eps > 0, Tendsto (r -> volume (closedBall x r ∩ {y | eps <= ||f y - l||}) / volume (closedBall x r)) (nhdsWithin 0 (Ioi 0)) (nhds 0). Exactly Defs 1.27 and 1.29, with non-strict inequality, closed balls, and Lebesgue outer measure (Lean's volume is the outer measure on arbitrary sets, so f need not be measurable).
Carrier/type: Prop on pairs (f, x); ENNReal division with denominator positive and finite for r > 0 (volume of closed ball in R^n, also n = 0, where it is 1), so no division-by-zero junk.
Representatives: the notion depends on f only through its a.e. class away from x but, as in the source, it is stated for a given representative with the value f(x) at x; no quotient issue.
Characterizes the source's notion: yes, it is the definition.
Arbitrary choices: none.
Remark on the note (not on the Lean): the note's Fidelity paragraph cites "Definition 1.28, p. 57" and an r^n denominator for the source; the printed source is Definition 1.27 (p. 56) with L^n(B(x,r)) in the denominator. This is a documentation slip that does not affect the definition, which is correct against the source.

## Vacuity / junk values
Not vacuous (continuous f is approximately continuous at every point). No junk values.

## Mechanical warnings
None.

Verdict: PASS
