# Audit of Mathlib-Convex-On (system claude)

## Premises (from the source, which is Mathlib's definition)

`ConvexOn K s f := Convex K s /\ forall x in s, forall y in s, forall a b : K, 0 ≤ a -> 0 ≤ b -> a + b = 1 -> f (a • x + b • y) ≤ a • f x + b • f y`. Instances: `Semiring K`, `PartialOrder K`, `AddCommMonoid E`, `AddCommMonoid beta`, `PartialOrder beta`, `SMul K E`, `SMul K beta` (no module axioms, no ordered-ring axioms).

## Definition verdicts

- Body: matches exactly: the convexity of s plus the Jensen inequality for two points with a, b ≥ 0 summing to 1.
- Carrier/type: `Prop`.
- Representatives: not applicable (a property of the function on s, and f is used only through values on s).
- Characterizes the source's meaning: yes; for K = R this is the usual convex function on a convex set.
- Arbitrary choice/junk: none. The empty set case holds vacuously (convex), as the note says.
- Imprecision (not misleading): the note says "ordered semiring" acting on "partially ordered additive commutative monoid". Mathlib asks only for a `Semiring` with a `PartialOrder` and bare `SMul` actions, with no compatibility between the order and the ring structure. The note's setting is thus narrower than the Lean, never wider, so every reading of the note is valid for the Lean. The note's remark that convexity of s is part of the conjunction is accurate.
- Links resolve.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| K semiring with partial order | typing |
| E additive commutative monoid with SMul K E | typing |
| beta partially ordered additive commutative monoid with SMul K beta | typing |
| s subset of E | source |
| f : E -> beta | source |

## Mechanical warnings

None: Prop with explicit arguments.

Verdict: PASS
