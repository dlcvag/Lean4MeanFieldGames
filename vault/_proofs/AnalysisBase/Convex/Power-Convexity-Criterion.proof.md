---
note: "Power-Convexity-Criterion"
lean_digest: "sha256:0945b459f647206f85b83a513e448a7ffd8fcee596e54ce0dd37cb269e58cd71"
---

<!-- generated:start -->
# Proof of Convexity or concavity of a power from a differential inequality

The record of the Lean proof of [[Power-Convexity-Criterion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convexOn_rpow_of_mul_deriv2_ge`, in `AnalysisBase.Convex.PowerLogCriteria`
- `AnalysisBase.Convex.concaveOn_rpow_of_mul_deriv2_ge`, in `AnalysisBase.Convex.PowerLogCriteria`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Second-Derivative-Of-Rpow]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_nonneg`, `mul_nonpos_of_nonpos_of_nonneg`, `one_ne_zero`
- Mathlib.Analysis (13): `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.rpow`, `DifferentiableOn.mono`, `IsOpen.uniqueDiffOn`, `Real.rpow_pos_of_pos`, `concaveOn_of_deriv2_nonpos`, `contDiffOn_const`, `convexOn_of_deriv2_nonneg`, `convex_Icc`, `derivWithin_of_isOpen`
- Mathlib.Order (4): `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `subset_trans`
- Mathlib.Topology (2): `ContinuousOn.mono`, `interior_Icc`

The proof also uses 128 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
