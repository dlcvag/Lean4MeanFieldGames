# Mathlib-Strong-Dual: Claude fidelity audit

Verdict: FAIL. The definition is described correctly, but the Statement asserts that M' is a Banach space whenever R is a normed field and M is seminormed. This is false without completeness of R.

## Premises from the source

The source is Mathlib, `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:96`: `abbrev StrongDual (R) [Semiring R] [TopologicalSpace R] (M) [TopologicalSpace M] [AddCommMonoid M] [Module R M] : Type _ := M →L[R] R`, with docstring "the space of continuous linear functionals ... equipped with the topology of uniform convergence on bounded subsets". The norm and Banach structure on it come from `ContinuousLinearMap` instances: for `NontriviallyNormedField 𝕜` and a seminormed normed space E it is a normed space, and `CompleteSpace (E →L[𝕜] F)` needs `CompleteSpace F` (`Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean:177`; the converse in `Mathlib/Analysis/Normed/Operator/CompleteCodomain.lean`, `completeSpace_continuousLinearMap_iff`, for separating dual).

## Source against note

- Carrier and body (the type `M →L[R] R`, abbreviation, topology of uniform convergence on bounded sets): correct.
- The note says R is a "topological semiring" and M a "topological R-module". Lean only needs `Semiring R`, `TopologicalSpace R`, `TopologicalSpace M`, `AddCommMonoid M`, `Module R M`; no continuity of operations. The note's hypotheses are stronger than needed, which is harmless for the claims about the type itself.
- The operator-norm formula sup over ‖x‖ ≤ 1 is the norm on the dual of a normed space over a nontrivially normed field: correct.
- Defect: "When R is a normed field and M is a seminormed R-space, M' is a Banach space". The completeness of M →L[R] R needs R complete. Counterexample: R = ℚ with the absolute value, M = ℚ; then M' ≅ ℚ, which is not complete. Mathlib's own completeness instance requires `CompleteSpace` of the codomain. A reader of the note could rely on this false claim. The same statement also needs a nontrivially normed field for the norm instance, not merely a normed field.
- Links (Lp-Duality-*, Lp-Reflexive*, etc.) exist. The Behaviour remarks (abbreviation; WeakDual has the same elements, weak-star topology) are correct.

## Note against Lean

| Binder or hypothesis | Classification |
|---|---|
| `R`, `Semiring R` | source |
| `TopologicalSpace R` | source |
| `M`, `TopologicalSpace M`, `AddCommMonoid M`, `Module R M` | source |
| "topological semiring" and "topological module" (the note's wording, continuity of operations) | typing |
| "normed field" and "seminormed space" in the Banach clause, without completeness of R | excess |

## Vacuity, junk values, readability

The definition itself is nonvacuous and has no junk values (it is a type). The failure is only in the Banach clause.

## Constants and witnesses

None.

## Mechanical warnings

No `Prop` with no arguments appears in the closure.

## Suggested fix

Say "when R is a complete nontrivially normed field (for example ℝ or ℂ) and M is a seminormed R-space, M' is a Banach space under the dual operator norm", and drop or weaken "topological semiring/module".
