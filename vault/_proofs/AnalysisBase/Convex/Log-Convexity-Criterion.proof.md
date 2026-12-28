---
note: "Log-Convexity-Criterion"
lean_digest: "sha256:28eefd9a3c1f84eb796e87883e365e2addc3a0a57feae2007a216c280f610050"
---

<!-- generated:start -->
# Proof of Log-convexity of a positive function from a differential inequality

The record of the Lean proof of [[Log-Convexity-Criterion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convexOn_log_of_mul_deriv2_ge`, in `AnalysisBase.Convex.PowerLogCriteria`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `div_nonneg`, `one_ne_zero`, `sq_nonneg`
- Mathlib.Analysis (16): `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.log`, `DifferentiableAt.hasDerivAt`, `DifferentiableOn.mono`, `DifferentiableWithinAt.differentiableAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.deriv`, `HasDerivAt.div`, `HasDerivAt.log`, `IsOpen.uniqueDiffOn`, `convexOn_of_deriv2_nonneg`, `convex_Icc`, `derivWithin_of_isOpen`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `le_of_not_gt`, `subset_trans`
- Mathlib.Topology (3): `ContinuousOn.mono`, `IsOpen.mem_nhds`, `interior_Icc`

The proof also uses 203 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
