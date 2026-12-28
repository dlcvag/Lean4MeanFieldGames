---
note: "Cylinder-First-Order-HJB-Comparison"
lean_digest: "sha256:e4baf1c2af632a38769af3caaabbad5e607ae3c1fc3c19cdcc3d566731945185"
---

<!-- generated:start -->
# Proof of Comparison principle for first-order HJB equations on the cylinder

The record of the Lean proof of [[Cylinder-First-Order-HJB-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.cylinder_firstOrder_hjb_comparison`, in `MFG.Uniqueness.TimeDependentComparison`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Int.floor_le`, `Int.lt_floor_add_one`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_pos`, `inv_nonneg`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_nonpos`, `sub_pos`, `zero_apply`, `zero_le_one`, `zero_sub`
- Mathlib.Analysis (24): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.prodMk`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.fun_sub`, `HasDerivAt.prodMk`, `HasDerivAt.tendsto_slope_zero_right`, `HasDerivAt.unique`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsLocalMax.fderiv_eq_zero`, `PiLp.continuous_toLp`, `PiLp.ext`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_prodMk_right`
- Mathlib.Data (4): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.MeasureTheory (1): `MeasurableEquiv.symm_apply_apply`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.not_ge`, `LT.lt.trans_le`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`
- Mathlib.Topology (14): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `ContinuousLinearMap.sub_apply`, `Ioo_mem_nhdsGT`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_fst`, `isCompact_univ_pi`, `le_of_tendsto`

The proof also uses 323 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
