---
note: "Taylor-Poly-Remainder-Bound"
lean_digest: "sha256:847481aac0a76bbc63653c2e165f22bcfebcc1a4adba007564d936810b8fca50"
---

<!-- generated:start -->
# Proof of Taylor remainder bound for $C^{k+1}$ functions on a convex open set

The record of the Lean proof of [[Taylor-Poly-Remainder-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le`, in `AnalysisBase.Holder.TaylorJets`

## Prerequisites

### Used in the statement

- [[Taylor-Poly]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Finset.prod_const`, `Finset.sum_congr`, `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_one`, `inv_pos_of_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_nonneg`, `sub_nonneg`, `sub_nonneg_of_le`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (11): `ContDiffOn.contDiffAt`, `ContinuousMultilinearMap.le_opNorm`, `Convex.add_smul_sub_mem`, `Real.norm_eq_abs`, `Real.norm_natCast`, `integral_pow`, `map_add_eq_sum_add_integral_iteratedFDeriv`, `norm_inv`, `norm_nonneg`, `norm_pow`, `norm_smul`
- Mathlib.Data (8): `Fintype.card_fin`, `Nat.cast_add`, `Nat.cast_mul`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.factorial_pos`, `Nat.factorial_succ`
- Mathlib.MeasureTheory (4): `Continuous.intervalIntegrable`, `intervalIntegral.integral_comp_sub_left`, `intervalIntegral.integral_mul_const`, `intervalIntegral.norm_integral_le_of_norm_le`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `le_of_lt`, `ne_of_gt`
- Mathlib.Topology (7): `Continuous.comp'`, `Continuous.fun_pow`, `Continuous.fun_sub`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id'`, `continuous_mul_const`

The proof also uses 219 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
