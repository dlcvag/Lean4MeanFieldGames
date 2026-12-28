---
note: "Conjugate-Optimizer"
lean_digest: "sha256:68a29346c80d05cf37ace09d3fc876be831fc0178e58b527d39835c86238a451"
---

<!-- generated:start -->
# Proof of Unique optimizer and inverse derivatives of a Euclidean conjugate

The record of the Lean proof of [[Conjugate-Optimizer]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_optimizer`, in `AnalysisBase.Convex.ConjugateOptimizer`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Subgradient-Field-Gradient]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `div_one`, `inv_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (23): `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `Differentiable.continuous`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `IsLocalMax.hasFDerivAt_eq_zero`, `LinearMap.concaveOn`, `Real.rpow_add_one`, `StrictConvexOn.eq_of_isMinOn`, `StrictConvexOn.sub_concaveOn`, `continuous_norm`, `convex_univ`, `dist_zero_right`, `ext_inner_right`, `inner_add_left`, `inner_sub_right`, `inner_zero_right`, `norm_nonneg`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_smul_left`, `tendsto_rpow_atTop`
- Mathlib.Data (5): `EReal.coe_le_coe_iff`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Order (28): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.neBot_inf_comap_iff_map'`, `Filter.tendsto_atTop_atTop`, `Filter.tendsto_comap`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `iSup_le`, `inf_le_left`, `inf_le_right`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (16): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.sub`, `Continuous.tendsto`, `Filter.Tendsto.prodMk_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.tendsto_nhds_of_unique_mapClusterPt`, `Metric.mem_closedBall`, `continuous_fst`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_self`, `eventually_lt_nhds`, `le_of_tendsto_of_tendsto`, `tendsto_const_nhds`

The proof also uses 348 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
