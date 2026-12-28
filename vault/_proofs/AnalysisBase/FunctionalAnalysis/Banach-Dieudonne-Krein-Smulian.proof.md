---
note: "Banach-Dieudonne-Krein-Smulian"
lean_digest: "sha256:ac747c1a7e37fcc7964960fe9cae3f6b5007678525b49ddb6c5c525e8727796f"
---

<!-- generated:start -->
# Proof of Banach-Dieudonne-Krein-Smulian Theorem

The record of the Lean proof of [[Banach-Dieudonne-Krein-Smulian]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.banach_dieudonne_krein_smulian`, in `AnalysisBase.FunctionalAnalysis.KreinSmulian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (50): `CharP.cast_eq_zero`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Pi.sub_apply`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `exists_nat_ge`, `exists_nat_gt`, `half_lt_self`, `half_pos`, `inv_anti₀`, `inv_inv`, `inv_lt_comm₀`, `inv_mul_cancel₀`, `inv_mul_eq_div`, `inv_pos`, `le_abs_self`, `le_inv_mul_iff₀`, `lt_add_of_pos_left`, `map_add`, `map_neg`, `map_sum`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_inv`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `neg_mul`, `neg_neg_of_pos`, `one_le_div`, `one_mul`, `smul_eq_mul`, `sub_apply`, `sub_self`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (27): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.linear_image`, `Convex.translate_preimage_right`, `NormedSpace.Dual.toWeakDual_continuous`, `Real.norm_eq_abs`, `Summable.of_norm_bounded`, `WeakDual.isClosed_closedBall`, `WeakDual.isCompact_closedBall`, `convex_ball`, `dist_eq_norm`, `dist_zero_right`, `geometric_hahn_banach_open`, `lp.coeFn_sub`, `lp.coeFn_sum`, `lp.ext`, `lp.norm_apply_le_norm`, `lp.norm_le_of_forall_le`, `lp.single_apply_ne`, `lp.single_apply_self`, `memℓp_infty`, `norm_add_le`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Basic (3): `ENNReal.top_ne_zero`, `Set.toFinite`, `eq_or_ne`
- Mathlib.Data (22): `Finset.mem_filter`, `Finset.mem_image_of_mem`, `Finset.mem_union`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.biUnion`, `Set.Finite.image`, `Set.Finite.mem_toFinset`, `Set.Finite.subset`, `Set.disjoint_left`, `Set.eq_empty_or_nonempty`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.mem_iInter₂`, `Set.mem_image`, `Set.mem_inter_iff`, `Set.mem_ofPred_eq`, `Set.mem_preimage`, `Set.mem_univ`, `Set.preimage_inter`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (21): `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_cofinite`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans_le`, `Set.finite_Iio`, `Set.mem_Iio`, `Set.mem_iInter`, `Set.mem_iUnion`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `not_le`, `not_lt`, `not_lt_of_ge`
- Mathlib.Topology (28): `Continuous.add`, `Continuous.tendsto`, `HasSum.eq_1`, `HasSum.mapL`, `HasSum.unique`, `IsClosed.inter`, `IsClosed.preimage`, `IsCompact.elim_finite_subfamily_closed`, `IsCompact.of_isClosed_subset`, `Metric.closedBall_mem_nhds`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.tendsto_atTop`, `Metric.tendsto_nhds`, `Summable.hasSum`, `Summable.mul_right`, `SummationFilter.unconditional_filter`, `WeakDual.eval_continuous`, `continuous_const`, `continuous_id`, `isClosed_le`, `isOpen_compl_iff`, `isOpen_iff_forall_mem_open`, `isOpen_lt`, `summable_of_sum_le`

The proof also uses 390 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
