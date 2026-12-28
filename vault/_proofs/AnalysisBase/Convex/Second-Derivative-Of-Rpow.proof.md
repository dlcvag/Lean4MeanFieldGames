---
note: "Second-Derivative-Of-Rpow"
lean_digest: "sha256:a1d2924ee1009fda4bef708edadb6c37df5c32e55e78b21d6b125e03ba82aede"
---

<!-- generated:start -->
# Proof of Second derivative of a power of a positive function

The record of the Lean proof of [[Second-Derivative-Of-Rpow]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.deriv2_rpow_eq`, in `AnalysisBase.Convex.PowerLogCriteria`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `one_ne_zero`
- Mathlib.Analysis (14): `ContDiffOn.congr`, `ContDiffOn.derivWithin`, `ContDiffOn.differentiableOn`, `DifferentiableAt.hasDerivAt`, `DifferentiableWithinAt.differentiableAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_mul`, `HasDerivAt.rpow_const`, `IsOpen.uniqueDiffOn`, `Real.rpow_add`, `Real.rpow_one`, `derivWithin_of_isOpen`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`
- Mathlib.Topology (1): `IsOpen.mem_nhds`

The proof also uses 173 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
