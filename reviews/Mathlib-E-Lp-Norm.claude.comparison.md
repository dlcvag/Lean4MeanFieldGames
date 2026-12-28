# Audit of Mathlib-E-Lp-Norm (system claude)

## Premises (from the source, which is Mathlib's definition and docstring)

`eLpNorm f p mu := if AEStronglyMeasurable f mu then (if p = 0 then 0 else if p = infinity then eLpNormEssSup f mu else eLpNorm' f p.toReal mu) else infinity`, where `eLpNorm' f q mu = (∫⁻ a, ‖f a‖ₑ ^ q ∂mu) ^ (1 / q)` and `eLpNormEssSup f mu = essSup (‖f ·‖ₑ) mu`. Types: `f : alpha -> eps` with `[ENorm eps] [TopologicalSpace eps]`, p : ENNReal, mu a measure. Docstring: 0 for p = 0, integral form for 0 < p < infinity, essSup for p = infinity, and infinity if f is not a.e. strongly measurable.

## Definition verdicts

- Body: the note's case split reproduces the Lean exactly, including the order of the tests (non-measurable gives infinity even for p = 0). p_R in the note is `p.toReal`, which is positive in the middle case.
- Carrier/type: `ENNReal` (a value in [0, infinity]); eps with an extended norm and a topology, as in the Lean.
- Representatives: the value is invariant under a.e. changes of f (the lintegral and essSup are, and so is AEStronglyMeasurable).
- Characterizes what the source means: yes, it is the L^p seminorm in [0, infinity]; it is a seminorm only on the finite part, and the note says infinity can occur and describes the junk convention. The p = 0 value 0 is Mathlib's convention (the true L^0 quantity would be different), and the note states it as a convention.
- Arbitrary choice/junk: the conventions for p = 0 and for a non-measurable f are junk-like but are stated in the note's Behaviour section. The note's bullet that a finite bound forces a.e. strong measurability is correct.
- Links resolve.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| alpha with measurable space, mu | source |
| eps with ENorm and TopologicalSpace | typing |
| f : alpha -> eps | source |
| p : [0, infinity] | source |

## Mechanical warnings

None: function-valued definition with explicit arguments.

Verdict: PASS
