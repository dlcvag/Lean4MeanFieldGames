# Fidelity audit (claude): Measure-Theoretic-Interior

## Premises from the source
Evans and Gariepy 2015, Definition 5.13 (p. 250). E subset R^n is L^n-measurable. The measure theoretic interior is I = set of x in R^n with lim_{r -> 0} L^n(B(x,r) minus E) / r^n = 0, where B(x,r) is the closed ball (their convention) and r -> 0 means r -> 0 from above.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | source | dimension of R^n |
| s : Set (EuclideanSpace R (Fin n)), arbitrary | ruled | section 14 generalization: source asks E measurable; the formula makes sense for any set via outer measure and agrees with the source on measurable sets (the formula is identical). Sketch: nothing to prove for a definition except that on measurable sets it is the source formula, which it is verbatim |
| x : the point (set-builder variable), r > 0 along nhdsWithin 0 (Ioi 0) | source | limit r -> 0+ |
| denominator volume(closedBall x r) in place of r^n | source | equivalent form of the source's r^n: volume(closedBall x r) = r^n * volume(closedBall 0 1) with the constant positive finite for every n, so the limit is 0 for one denominator iff for the other; the note cites a Lean lemma for this and I confirm the scaling identity (Haar measure scales by r^n in dimension n, and the unit ball of EuclideanSpace has positive finite volume, equal to 1 for n = 0) |

## Note against Lean
Lean: measureTheoreticInterior s := {x | Tendsto (r -> volume (closedBall x r \ s) / volume (closedBall x r)) (nhdsWithin 0 (Ioi 0)) (nhds 0)}. ENNReal division: for r > 0 the closed ball has positive finite volume, so the quotient is the genuine ratio (no 0/0 or top/top). Values for r <= 0 are irrelevant to the filter. The set difference is closedBall minus s, matching B(x,r) - E. Volume is outer measure, so nonmeasurable s is defined. n = 0: balls are the single point with volume 1, I(E) = E for the one-point space with E empty or full (ratio constant 0 or 1): sensible.

## Definition verdicts
Body: correct. Type: Set in the Euclidean space. Representatives: depends on s itself, not on an a.e. class (as in the source, where it is shown that I differs from E by a null set). Characterizes the source concept for measurable E: yes verbatim. Arbitrary choices: none.

Verdict: PASS
