---
note: "Hille-Yosida"
lean_digest: "sha256:0f68e191060745fe5190a731d565b58a0f84912312a1c0e05f20f76c0b6085b2"
---

<!-- generated:start -->
# Proof of Hille–Yosida theorem for maximal monotone linear operators

The record of the Lean proof of [[Hille-Yosida]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.hilleYosida`, in `AnalysisBase.Monotone.HilleYosida`

## Prerequisites

### Used in the statement

- [[Monotone-Linear-Operator]]
- [[Maximal-Monotone-Linear-Operator]]

### Used only in the proof

- [[Notation]]
- [[Monotone-Resolvent]]
- [[Yosida-Approximation]]

## Theorems used in the proof

- [[Maximal-Monotone-Dense-Closed-Resolvent]]
- [[Yosida-Approximation-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (55): `Even.pow_nonneg`, `LinearMap.map_sub`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.smul_mem`, `Submodule.sub_mem`, `abs_lt`, `abs_of_nonneg`, `abs_of_pos`, `add_zero`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `eq_add_of_sub_eq'`, `even_two_mul`, `exists_nat_gt`, `inv_lt_comm₀`, `map_neg`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_neg`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_apply_eq_self`, `one_div`, `one_mul`, `one_ne_zero`, `one_zsmul`, `pow_pos`, `smul_inv_smul₀`, `smul_neg`, `sq_le_sq`, `sq_lt_sq`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (43): `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.differentiableWithinAt`, `Filter.Tendsto.norm`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inner`, `HasDerivAt.sub`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.inner`, `HasDerivWithinAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `NormedSpace.exp.congr_simp`, `NormedSpace.exp_zero`, `Real.norm_eq_abs`, `abs_real_inner_le_norm`, `antitoneOn_of_deriv_nonpos`, `convex_Ici`, `dist_eq_norm`, `hasDerivAt_exp_smul_const'`, `hasDerivAt_id`, `inner_add_right`, `inner_neg_left`, `norm_add₃_le`, `norm_le_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `LinearPMap.mem_graph_iff`
- Mathlib.MeasureTheory (9): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasureTheory.StronglyMeasurable.stronglyMeasurableAtFilter`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.self_mem_Ici`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `max_eq_left`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (32): `Continuous.continuousAt`, `Continuous.max`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousWithinAt.mono`, `Filter.Tendsto.add`, `Filter.Tendsto.cauchySeq`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `Filter.Tendsto.pow`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `Ici_mem_nhds`, `IsClosed.mem_of_tendsto`, `Metric.cauchySeq_iff`, `Metric.continuousAt_iff`, `Metric.continuousWithinAt_iff`, `Metric.tendsto_atTop`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_id`, `interior_subset`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `mem_interior_iff_mem_nhds`, `tendsto_const_nhds`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 481 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
