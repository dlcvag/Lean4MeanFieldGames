---
note: "Value-Function-Lower-Bound"
lean_digest: "sha256:e6d0e4dab183f8760f7bcfed9ef8dd91eed86ce9270eeaa0e48ac99435c74c9e"
---

<!-- generated:start -->
# Proof of Lower bound on the value function for a time-dependent mean-field game

The record of the Lean proof of [[Value-Function-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.TimeDependentExistence.valueFunction_lower_bound`, in `MFG.TimeDependentExistence.FirstOrderEnergy`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_nonneg`, `Int.floor_le`, `Int.lt_floor_add_one`, `abs_lt`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_nonneg`, `div_one`, `div_pos`, `le_abs_self`, `mul_neg`, `mul_nonneg`, `mul_one`, `neg_abs_le`, `neg_eq_zero`, `neg_mul`, `one_mul`, `one_ne_zero`, `one_smul`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_le_iff_le_add'`, `sub_ne_zero`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_div`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (33): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sub`, `Continuous.clm_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.const_sub`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `IsLocalMin.hasDerivAt_eq_zero`, `contDiff_const`, `contDiff_id`, `convex_Ioo`, `exists_hasDerivAt_eq_slope`, `hasDerivAt_id`, `strictAntiOn_of_deriv_neg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (13): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_csSup`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `ne_of_gt`
- Mathlib.Topology (22): `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.smul`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `Metric.eventually_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `gt_mem_nhds`, `interior_Ioo`, `isCompact_univ_pi`

The proof also uses 393 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
