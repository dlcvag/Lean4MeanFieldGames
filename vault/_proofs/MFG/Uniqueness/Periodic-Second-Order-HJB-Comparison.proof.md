---
note: "Periodic-Second-Order-HJB-Comparison"
lean_digest: "sha256:b3e5c7a31b1fd821e94f892d035813d9bd66a132fc4baa44b2c47ca324775fc0"
---

<!-- generated:start -->
# Proof of Comparison principle for second-order periodic HJB equations

The record of the Lean proof of [[Periodic-Second-Order-HJB-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.periodic_secondOrder_hjb_comparison`, in `MFG.Uniqueness.TimeDependentComparison`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Finset.sum_congr`, `Finset.sum_nonpos`, `Finset.sum_sub_distrib`, `Int.floor_le`, `Int.lt_floor_add_one`, `add_zero`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_pos`, `inv_nonneg`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_neg_of_pos`, `one_le_two`, `one_ne_zero`, `one_smul`, `sub_eq_zero`, `sub_neg_eq_add`, `sub_nonpos`, `sub_pos`, `zero_apply`, `zero_le_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (31): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_sub`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp_hasDerivAt`, `IsLocalMax.deriv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `PiLp.continuous_toLp`, `PiLp.ext`, `contDiff_const`, `contDiff_id`, `deriv_const'`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `isLocalMin_of_deriv_deriv_pos`
- Mathlib.Data (3): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.not_ge`, `LT.lt.trans_le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`
- Mathlib.Topology (17): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.smul`, `Continuous.sub`, `ContinuousLinearMap.sub_apply`, `Ioo_mem_nhdsGT`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_fst`, `continuous_id`, `isCompact_univ_pi`, `le_of_tendsto`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
