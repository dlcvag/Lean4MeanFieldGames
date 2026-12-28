---
note: "Endpoint-Sequence-Spaces-Not-Reflexive"
lean_digest: "sha256:b086375cb5d66ce4c26f4a1335a93b876ca7c52dec6a50f5077ee5424abaabfb"
---

<!-- generated:start -->
# Proof of Non-Reflexivity of Endpoint Sequence Spaces

The record of the Lean proof of [[Endpoint-Sequence-Spaces-Not-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive`, in `AnalysisBase.Lp.SequenceSpaces`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Reflexive-Closed-Subspace]]
- [[Eberlein-Smulian-Sequential]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_insert`, `Pi.single_eq_same`, `Real.ringHom_apply`, `abs_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_one`, `abs_zero`, `add_apply`, `div_pos`, `half_lt_self`, `half_pos`, `map_sum`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (30): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `LinearIsometry.isometry`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_apply`, `LinearMap.mkContinuous_norm_le`, `Memℓp.summable`, `Real.le_norm_self`, `Real.norm_eq_abs`, `Real.rpow_one`, `Summable.norm`, `Summable.of_norm_bounded`, `dist_eq_norm`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `lp.ext`, `lp.memℓp`, `lp.norm_le_of_forall_sum_le`, `lp.norm_nonneg'`, `lp.norm_rpow_eq_tsum`, `lp.norm_single`, `lp.single_apply_ne`, `lp.single_apply_self`, `memℓp_gen'`, `norm_map`, `norm_mul`, `norm_nonneg`, `norm_sub_rev`, `norm_tsum_le_tsum_norm`, `norm_zero`
- Mathlib.Data (4): `Finset.induction_on`, `Finset.mem_range`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (17): `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Nat.cofinite_eq_atTop`, `StrictMono.injective`, `le_antisymm`, `le_of_lt`, `le_of_not_ge`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `not_lt`
- Mathlib.Topology (22): `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le_of_nonempty`, `Continuous.tendsto`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `Filter.cocompact_eq_cofinite`, `HasSum.tendsto_sum_nat`, `IsComplete.isClosed`, `IsUniformInducing.isComplete_range`, `Isometry.isUniformInducing`, `Metric.tendsto_atTop`, `Summable.hasSum`, `Summable.mul_right`, `Summable.tsum_add`, `Summable.tsum_const_smul`, `Summable.tsum_le_tsum`, `continuous_of_discreteTopology`, `tendsto_const_nhds`, `tendsto_nhds_of_eventually_eq`, `tendsto_nhds_unique`, `tsum_eq_single`, `tsum_mul_right`

The proof also uses 401 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
