# Audit of Measurable-Measure-Theoretic-Exterior (claude)

## Premises from the source (Evans-Gariepy 2015, Lemma 5.9(i), p. 250)
For Lebesgue-measurable E in R^n, the measure-theoretic interior I(E), exterior O(E) and boundary are Borel sets, where O(E) = {x : lim_{r->0} L^n(B(x,r) ∩ E)/L^n(B(x,r)) = 0} (closed balls, Def. 5.7 p. 235).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| n : N | typing | dimension, n=0 allowed (harmless) |
| s : Set (EuclideanSpace R (Fin n)) arbitrary | ruled | generalization: source assumes E measurable; plan.md sec. 14 permits a weaker-hypothesis statement; my proof sketch below shows it is true (decided by the owner, plan.md section 7 / section 14) |

Proof sketch for arbitrary s: Lebesgue outer measure is outer regular, so there is a Borel (measurable) hull C ⊇ s with vol(C ∩ closedBall x r) = vol(s ∩ closedBall x r) for every ball (take hull of s restricted to each ball of rational data, or a measurable hull for the countable family of balls, then a monotone-in-ball argument; in fact vol(A ∩ ball) outer measure of s ∩ ball equals that of C ∩ ball for a hull C of s with respect to the sigma-finite measure). Then O(s) = O(C), and the claim reduces to the measurable case. This is the cited proof idea.

## Note against source
Source's lemma assumes E measurable; Lean proves the stronger statement for arbitrary s, with Lebesgue outer measure (volume on all sets in Lean is the outer measure) which is the definition used in the source's statement of density. No restriction or loss. Conclusion is Borel measurability, MeasurableSet in the Borel sigma-algebra of EuclideanSpace (borel instance), the same as the source.

## Definition checks (measureTheoreticExterior, Spec)
Body: Tendsto of vol(closedBall ∩ s)/vol(closedBall) along 𝓝[>] 0 to 0 in ENNReal. Carrier correct. Independent of representatives: for measurable s a.e.-equal sets give the same value; for arbitrary s it uses outer measure as in the source. Characterizes the source's O(E) exactly. Division: vol(closedBall x r) is positive and finite for r>0 (also n=0, value 1), so no junk division. No arbitrary choices.

## Vacuity / junk values
Statement is an unconditional MeasurableSet claim about a genuine set, not vacuous (the set can be empty or nonempty, e.g. O(∅)=univ). No fderiv or integral.

## Mechanical warnings
None.

Verdict: PASS
