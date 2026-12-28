---
note: "Stationary-MFG-Ergodic-Constant-Upper-Bound"
lean_digest: "sha256:75e744f30c3912379c30c51318326ac1ec67e02c705535e1ec5a09df8d96cf50"
---

<!-- generated:start -->
# Proof of Upper bound on the ergodic constant of a stationary mean-field game

The record of the Lean proof of [[Stationary-MFG-Ergodic-Constant-Upper-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.StationaryExistence.ergodicConstant_le_sSup`, in `MFG.StationaryExistence.FirstOrderEnergy`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Finset.sum_eq_zero`, `Finset.sum_nonneg`, `abs_of_pos`, `add_zero`, `div_neg_iff`, `half_lt_self`, `half_pos`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `one_smul`, `sq`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (19): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `IsLocalMin.hasDerivAt_eq_zero`, `PiLp.ext`, `contDiff_const`, `exists_deriv_eq_slope`, `hasDerivAt_id`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (1): `MeasurableEquiv.symm_apply_apply`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `le_csSup`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (18): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.smul`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `Metric.eventually_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `gt_mem_nhds`, `isCompact_univ_pi`

The proof also uses 333 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
