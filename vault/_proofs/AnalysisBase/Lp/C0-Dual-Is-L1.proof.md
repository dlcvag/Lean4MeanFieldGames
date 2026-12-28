---
note: "C0-Dual-Is-L1"
lean_digest: "sha256:1b94fa78418bff14ba4187ac69bfc4f05061579ada60ca18efe4c6439a929232"
---

<!-- generated:start -->
# Proof of The Dual of $c_0$ Is Isometrically Isomorphic to $\ell^1$

The record of the Lean proof of [[C0-Dual-Is-L1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.c0_dual_is_l1`, in `AnalysisBase.Lp.SequenceSpaces`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_insert`, `Real.ringHom_apply`, `abs_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_one`, `abs_zero`, `add_apply`, `div_pos`, `half_lt_self`, `half_pos`, `map_sum`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_one`, `one_mul`, `smul_apply`, `smul_eq_mul`, `sub_self`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (21): `ContinuousLinearMap.le_opNorm`, `LinearMap.mkContinuous_norm_le`, `Memℓp.summable`, `Real.le_norm_self`, `Real.norm_eq_abs`, `Real.rpow_one`, `Summable.norm`, `Summable.of_norm_bounded`, `dist_eq_norm`, `dist_zero_right`, `lp.ext`, `lp.memℓp`, `lp.norm_le_of_forall_sum_le`, `lp.norm_nonneg'`, `lp.norm_rpow_eq_tsum`, `memℓp_gen'`, `norm_mul`, `norm_nonneg`, `norm_sub_rev`, `norm_tsum_le_tsum_norm`, `norm_zero`
- Mathlib.Data (3): `Finset.induction_on`, `Finset.mem_range`, `Nat.cast_one`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (15): `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Nat.cofinite_eq_atTop`, `le_antisymm`, `le_of_lt`, `le_of_not_ge`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `not_lt`
- Mathlib.Topology (17): `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le_of_nonempty`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `Filter.cocompact_eq_cofinite`, `HasSum.tendsto_sum_nat`, `Metric.tendsto_atTop`, `Summable.hasSum`, `Summable.mul_right`, `Summable.tsum_add`, `Summable.tsum_const_smul`, `Summable.tsum_le_tsum`, `continuous_of_discreteTopology`, `tendsto_nhds_of_eventually_eq`, `tendsto_nhds_unique`, `tsum_eq_single`, `tsum_mul_right`

The proof also uses 256 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
