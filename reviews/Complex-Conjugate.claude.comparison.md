# Audit of Complex-Conjugate (claude)

## Premises from the source (Brezis 2011, Sec. 11.4, p. 363; checked in the PDF)
E a complex Banach space, phi : E -> (-inf, +inf]; its conjugate phi* on E* (complex dual) is phi*(f) = sup_{x in E} { Re<f,x> - phi(x) }; Prop. 11.25 assumes phi convex, lsc, not identically +inf (these are hypotheses of theorems, not of the definition).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| E, NormedAddCommGroup E, NormedSpace C E | source | complex normed space (completeness is not needed to define it) |
| phi : E -> EReal | ruled | plan.md sec. 14 generalization: codomain widened from (-inf,+inf] to [-inf,+inf]; the definition is total and the sup formula is the same; properness is imposed where theorems need it (decided by the owner, plan.md section 7 / section 14) |
| f : StrongDual C E | source | complex continuous dual |

## Definition verdicts
Body: complexConjugate phi f = ⨆ x, (Re (f x) : EReal) - phi x. Matches the source formula exactly. EReal subtraction: the left operand is a finite real, so no top-minus-top ambiguity arises; phi x = +inf gives -inf (neutral for the sup), phi x = -inf gives +inf (the correct value of the supremum).
Carrier/type: EReal-valued function on StrongDual C E; correct.
Representatives: a function of phi pointwise; nothing quotiented.
Characterizes the source's notion: it is the definition; the sup over the empty type is not an issue since E nonempty (0 in E).
Arbitrary choices: none (no Classical.choose, junk values only the standard EReal conventions, which are the mathematical ones for the supremum).

## Vacuity / junk values
No derivative, integral or division. phi = +inf everywhere gives phi* = -inf, the mathematically correct value.

## Mechanical warnings
None.

Verdict: PASS
