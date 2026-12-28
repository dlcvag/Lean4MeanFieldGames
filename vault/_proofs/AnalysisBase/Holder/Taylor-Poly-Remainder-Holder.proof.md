---
note: "Taylor-Poly-Remainder-Holder"
lean_digest: "sha256:d2966ccf39c6b269d203d908814ffa4146cc81919dcb1d4363d311b3700dda69"
---

<!-- generated:start -->
# Proof of Taylor remainder bound for functions with Hölder $k$-th derivative

The record of the Lean proof of [[Taylor-Poly-Remainder-Holder]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.norm_sub_taylorPoly_le_of_holder`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.norm_le_of_holder_of_iteratedFDeriv_eq_zero`, in `AnalysisBase.Holder.TaylorJets`

## Prerequisites

### Used in the statement

- [[Taylor-Poly]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Taylor-Poly-Iterated-FDeriv]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Finset.prod_const`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_range_succ`, `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `abs_of_pos`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `div_one`, `inv_pos_of_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonneg_iff_of_pos_right`, `mul_one`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_nonneg`, `pow_pos`, `smul_smul`, `smul_sub`, `smul_zero`, `sub_apply`, `sub_nonneg`, `sub_nonneg_of_le`, `sub_self`, `sub_sub`, `sub_zero`, `zero_add`, `zero_apply`, `zero_le`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (19): `ContDiffAt.continuousAt_iteratedFDeriv`, `ContDiffOn.contDiffAt`, `ContinuousMultilinearMap.le_opNorm`, `Convex.add_smul_sub_mem`, `Real.norm_eq_abs`, `Real.norm_natCast`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_natCast`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `integral_pow`, `map_add_eq_sum_add_integral_iteratedFDeriv`, `norm_inv`, `norm_nonneg`, `norm_pos_iff`, `norm_pow`, `norm_smul`, `norm_zero`
- Mathlib.Data (9): `Finset.mem_range`, `Fintype.card_fin`, `Nat.cast_add`, `Nat.cast_mul`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.factorial_pos`, `Nat.factorial_succ`
- Mathlib.MeasureTheory (7): `Continuous.intervalIntegrable`, `ContinuousOn.intervalIntegrable`, `intervalIntegral.integral_comp_sub_left`, `intervalIntegral.integral_mul_const`, `intervalIntegral.integral_smul_const`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `Set.uIcc_of_le`, `le_of_lt`, `le_rfl`, `ne_of_gt`
- Mathlib.Topology (17): `Continuous.comp'`, `Continuous.continuousOn`, `Continuous.fun_pow`, `Continuous.fun_smul`, `Continuous.fun_sub`, `ContinuousAt.comp_of_eq`, `ContinuousAt.const_add`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.eval_const`, `ContinuousAt.fun_smul`, `ContinuousOn.smul`, `IsOpen.mem_nhds`, `continuousAt_const`, `continuousAt_id'`, `continuous_const`, `continuous_id'`, `continuous_mul_const`

The proof also uses 309 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
