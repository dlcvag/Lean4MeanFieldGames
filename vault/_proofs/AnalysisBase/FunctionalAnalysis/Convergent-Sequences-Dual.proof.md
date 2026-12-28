---
note: "Convergent-Sequences-Dual"
lean_digest: "sha256:54a3960afb9be00c1a1b875193adc4e9539aa773fb5fb040e5bb811c290c434b"
---

<!-- generated:start -->
# Proof of Dual Representation of the Space of Convergent Sequences

The record of the Lean proof of [[Convergent-Sequences-Dual]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.convergentSequences_strongDual_representation`, in `AnalysisBase.FunctionalAnalysis.SequenceDuals`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `AddSubmonoidClass.coe_finsetSum`, `Finset.mul_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_pi_single`, `Finset.sum_sub_distrib`, `Pi.single_eq_same`, `Pi.single_smul'`, `abs_add_le`, `abs_mul`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_sub_comm`, `add_le_add`, `add_nonneg`, `add_sub_cancel`, `add_zero`, `half_lt_self`, `half_pos`, `map_add`, `map_sum`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `neg_one_mul`, `one_mul`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (23): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Memℓp.summable`, `Real.le_norm_self`, `Real.norm_eq_abs`, `Real.rpow_one`, `Submodule.norm_coe`, `Summable.norm`, `Summable.of_norm`, `Summable.of_norm_bounded`, `lp.coeFn_sum`, `lp.ext`, `lp.norm_apply_le_norm`, `lp.norm_le_of_forall_le`, `lp.norm_rpow_eq_tsum`, `lp.single_apply_ne`, `lp.single_smul`, `memℓp_gen'`, `norm_mul`, `norm_nonneg`, `norm_tsum_le_tsum_norm`, `norm_zero`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (2): `ENNReal.top_ne_zero`, `Iff.not`
- Mathlib.Data (3): `Finset.mem_range`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_antisymm`, `le_trans`, `lt_of_le_of_lt`, `not_le`, `not_lt`
- Mathlib.Topology (19): `Continuous.tendsto`, `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `HasSum.tendsto_sum_nat`, `Metric.tendsto_atTop`, `Real.dist_0_eq_abs`, `Real.dist_eq`, `Summable.hasSum`, `Summable.mul_right`, `Summable.tsum_le_tsum`, `Topology.IsInducing.subtypeVal`, `Topology.IsInducing.tendsto_nhds_iff`, `le_of_tendsto`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tsum_eq_single`, `tsum_mul_right`

The proof also uses 299 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
