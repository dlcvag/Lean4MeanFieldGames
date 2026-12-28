# Audit of Mathlib-AE-Eq-Fun (system claude)

## Premises (from the source, which is Mathlib's docstring and definition)

`MeasureTheory.AEEqFun` (Mathlib/MeasureTheory/Function/AEEqFun.lean) is documented as the space of equivalence classes of almost everywhere strongly measurable functions, two being equivalent when they differ on a null set. Premises: a measurable space alpha with a measure mu, a topological space beta, no other structure.

## Definition verdicts

- Body: `Quotient (mu.aeEqSetoid beta)`, i.e. the quotient of `{f // AEStronglyMeasurable f mu}` by `f =ᵐ[mu] g`. The note says exactly this; `{x | f x ≠ g x}` null is the meaning of `=ᵐ`. Verdict: matches.
- Carrier/type: `Type (max u_1 u_2)`; the note's carrier (quotient of the a.e. strongly measurable subtype) is right and the link to Mathlib-AE-Strongly-Measurable is right.
- Well defined independently of representatives: it is the quotient itself, so yes by construction.
- Characterizes what the source means: yes, this is the standard L^0 for Bochner-measurable functions.
- Arbitrary choice or junk value: none in the definition (the choice appears only in `cast`).
- Behaviour bullets checked: for mu = 0 any two functions are equal a.e., so the type is a subsingleton; it has a point when beta is nonempty or alpha is empty (the note's wording about "empty if alpha nonempty and beta empty" is correct, and leaves out only the harmless case alpha and beta both empty, which gives one point). Lifting of operations along continuous operations is Mathlib's design. Fidelity remark on Borel-free formation of the quotient is accurate.
- Links: all wiki links resolve to existing notes. Not misleading.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| alpha, measurable space structure on alpha | typing |
| beta, topological space structure | standing |
| mu, a measure on alpha | source |

## Mechanical warnings

`mfg.py coherence` has no warning for this statement: it is a `Type`-valued definition with explicit arguments, with no argument-free Prop in its closure.

Verdict: PASS
