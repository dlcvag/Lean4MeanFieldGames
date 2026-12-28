# Audit of Mathlib-AE-Eq-Fun-Cast (system claude)

## Premises (from the source, which is Mathlib's docstring and definition)

Mathlib's docstring: coercion from a.e. equivalence classes to functions, ensuring that if the class has a constant representative then that one is chosen. Definition: `if h : exists b, f = mk (const alpha b) _ then const alpha (Classical.choose h) else AEStronglyMeasurable.mk _ (Quotient.out f).2`. Premises: alpha measurable space, mu a measure, beta a topological space, f a class.

## Definition verdicts

- Body: matches. The note states the constant case and the other case (strongly measurable representative `AEStronglyMeasurable.mk` of `Quotient.out f`); both are correct.
- Carrier/type: `alpha -> beta`; the note says so.
- Representatives: the output depends only on the class f (Quotient.out is a function of the class, and the constant is chosen from the class), so it is well defined on classes. The result is a representative of the class (a.e. equal to any representative), not a canonical function.
- Characterizes what the source means: it only characterizes the representative up to a.e. equality, and the note's second bullet says that only a.e. statements about `cast f` are meaningful. That is right and not misleading.
- Arbitrary choice: yes, `Classical.choose` and `Quotient.out`; the note discloses the use of choice. The note's wording "even if mu(alpha) = 0" is correct.
- Links resolve.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| alpha with measurable space, mu | source |
| beta with topological space | standing |
| f, an element of the a.e. equivalence class space | source |

## Mechanical warnings

None: `cast` returns a function, so no argument-free Prop is in the closure.

Verdict: PASS
