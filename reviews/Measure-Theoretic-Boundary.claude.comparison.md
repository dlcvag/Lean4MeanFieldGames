# Fidelity audit (claude): Measure-Theoretic-Boundary

## Premises from the source
Evans and Gariepy 2015, Definition 5.7 (p. 235): for E subset R^n (L^n-measurable in that context) the measure theoretic boundary is the set of x with limsup_{r->0} L^n(B(x,r) cap E)/r^n > 0 and limsup_{r->0} L^n(B(x,r) minus E)/r^n > 0. The Remark after Definition 5.13 (p. 250): boundary of E equals R^n minus (I union O), where I (interior) and O (exterior) are the points where the density of the complement, respectively E, is 0.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | source | dimension |
| s : arbitrary Set | ruled | section 14 generalization of measurable E to arbitrary sets, via outer measure; the formula is the source formula and agrees with it on measurable sets |
| boundary defined as univ minus (interior union exterior) | source | exactly the Remark on p. 250 |

## Note against source
x is not in I union O iff the ratio of L^n(B minus E) to r^n does not tend to 0 and the ratio for E does not tend to 0. Since the ratios are nonnegative, not tending to 0 is equivalent to limsup > 0. So the complement of I union O is the set in Definition 5.7, as the note claims. The denominator r^n versus volume(closedBall) differ by the positive finite constant, as in the interior note.

## Note against Lean
Lean: univ \ (measureTheoreticInterior s union measureTheoreticExterior s), with the two sets defined by Tendsto of volume(closedBall x r minus s)/volume(closedBall x r) and the version with intersection to 0 along nhdsWithin 0 (Ioi 0). The ENNReal ratios of outer measures never degenerate for r > 0. Exterior is the same with s in place of its complement, as in the source. Correct.

## Definition verdicts
Body: correct. Type: Set. Independent of choices: yes. It characterizes the source's measure theoretic boundary (I checked the equivalence limsup > 0 iff not tending to 0 for nonnegative functions; that is the only content). No arbitrary choice or junk value.

Verdict: PASS
