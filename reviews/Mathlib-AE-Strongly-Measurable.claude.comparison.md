# Audit of Mathlib-AE-Strongly-Measurable (system claude)

## Premises (from the source, which is Mathlib's definition and docstring)

`AEStronglyMeasurable f mu := exists g, StronglyMeasurable g /\ f =ᵐ[mu] g`, with `StronglyMeasurable g` meaning g is a pointwise limit of a sequence of `SimpleFunc`s (measurable fibers, finite range). Variables: f : alpha -> beta, beta topological; Lean carries two sigma-algebras (m for strong measurability, m0 for the measure), usually equal.

## Definition verdicts

- Body: the note says there is a strongly measurable g equal to f mu-a.e.; that is the Lean body.
- Carrier/type: `Prop`; correct. No structure on beta beyond a topology.
- Representatives: the property is invariant under a.e. changes of f, as it should be.
- Characterizes the source's meaning: yes, this is Bochner's strong measurability a.e. The Pettis remark (equivalent to AEMeasurable for separable metrizable Borel targets) is correct.
- Arbitrary choice or junk: none; an existential, no junk values.
- Behaviour: for mu = 0, any f into a nonempty beta (or with alpha empty) qualifies, using a constant g; this is right.
- Minor remark: the note does not mention that the Lean statement allows the strongly measurable sigma-algebra m to differ from the measure's sigma-algebra m0; with the usual m = m0 it agrees, so the note is not misleading.
- Links resolve.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| alpha with measurable space (both sigma-algebra arguments) | typing |
| beta with topological space | standing |
| f : alpha -> beta | source |
| mu, a measure | source |

## Mechanical warnings

None: it is a Prop with explicit arguments f and mu.

Verdict: PASS
