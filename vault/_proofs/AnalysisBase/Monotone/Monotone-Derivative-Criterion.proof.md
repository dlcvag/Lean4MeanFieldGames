---
note: "Monotone-Derivative-Criterion"
lean_digest: "sha256:4b04e66834cc6875dad0e5dcfed1bc68431c945e2a4252a272ab3f64b99c7490"
---

<!-- generated:start -->
# Proof of Derivative criterion for monotone operators

The record of the Lean proof of [[Monotone-Derivative-Criterion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.isMonotoneOperator_iff_fderiv_nonneg`, in `AnalysisBase.Monotone.DerivativeCriterion`
- `AnalysisBase.Monotone.strongMonotone_iff_fderiv_le`, in `AnalysisBase.Monotone.DerivativeCriterion`
- `AnalysisBase.Monotone.strongMonotone_iff_pairing_deriv`, in `AnalysisBase.Monotone.DerivativeCriterion`
- `AnalysisBase.Monotone.inner_sub_nonneg_iff_inner_fderiv_nonneg`, in `AnalysisBase.Monotone.DerivativeCriterion`
- `AnalysisBase.Monotone.strongMonotone_inner_iff_inner_fderiv_le`, in `AnalysisBase.Monotone.DerivativeCriterion`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_zero`, `inv_mul_eq_div`, `le_div_iff₀`, `le_of_mul_le_mul_right`, `map_sub`, `mul_one`, `mul_pow`, `neg_zero`, `one_smul`, `sub_apply`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (21): `ContinuousLinearMap.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inner`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp_hasDerivAt`, `Real.norm_of_nonneg`, `convex_Icc`, `hasDerivAt_const`, `hasDerivAt_id`, `inner_smul_right`, `inner_sub_left`, `inner_zero_right`, `monotoneOn_of_hasDerivWithinAt_nonneg`, `norm_smul`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `le_of_not_gt`
- Mathlib.Topology (12): `Continuous.add`, `Continuous.continuousAt`, `Continuous.smul`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.preimage_mem_nhds`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id`, `ge_of_tendsto`, `interior_subset`, `mem_nhdsWithin_of_mem_nhds`, `self_mem_nhdsWithin`

The proof also uses 280 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
