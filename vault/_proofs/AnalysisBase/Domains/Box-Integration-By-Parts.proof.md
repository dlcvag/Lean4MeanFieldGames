---
note: "Box-Integration-By-Parts"
lean_digest: "sha256:a76368f2a01e90ef3099aace67d645d2a9e6a445ead5d1e528b1c5378ceb32f4"
---

<!-- generated:start -->
# Proof of Integration by parts on a box

The record of the Lean proof of [[Box-Integration-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_integration_by_parts`, in `AnalysisBase.Domains.BoxIntegrationByParts`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Gauss-Green]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.sum_eq_single`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_apply`, `neg_eq_zero`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (13): `ContDiff.contDiffAt`, `ContDiffAt.comp`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContDiffAt.mul`, `ContinuousAt.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `fderiv_fun_mul`
- Mathlib.Data (3): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `ContinuousOn.integrableOn_Icc`, `MeasureTheory.integral_add`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `measurableSet_Icc`
- Mathlib.Topology (4): `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.single_apply`, `ContinuousOn.mul`, `continuousAt_const`

The proof also uses 221 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
