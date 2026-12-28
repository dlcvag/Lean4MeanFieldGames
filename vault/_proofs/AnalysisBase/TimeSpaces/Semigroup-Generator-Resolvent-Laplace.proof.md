---
note: "Semigroup-Generator-Resolvent-Laplace"
lean_digest: "sha256:2d01480255900e42e0d79efdb7e40c8d855618dc3f3d3b9d6539618c682ace8a"
---

<!-- generated:start -->
# Proof of Laplace transform representation of a generator's resolvent

The record of the Lean proof of [[Semigroup-Generator-Resolvent-Laplace]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.semigroupGenerator_unboundedResolvent`, in `AnalysisBase.TimeSpaces.SemigroupGenerator`

## Prerequisites

### Used in the statement

- [[C0-Semigroup]]
- [[Contraction-Semigroup]]
- [[Mathlib-Integral]]
- [[Semigroup-Generator]]
- [[Unbounded-Resolvent-Set]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

- [[Semigroup-Generator-Dense-And-Closed]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Right.add_pos_of_nonneg_of_pos`, `abs_of_pos`, `add_comm`, `add_sub_cancel_left`, `half_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_smul_smul₀`, `lt_add_of_pos_right`, `map_add`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_lt_zero`, `neg_mul`, `neg_zero`, `one_mul`, `one_smul`, `smul_add`, `smul_smul`, `smul_sub`, `sub_pos`, `sub_sub_cancel`, `sub_zero`, `zero_add`
- Mathlib.Analysis (16): `Continuous.rexp`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.exp`, `HasDerivAt.tendsto_slope_zero_right`, `Real.exp_add`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_of_nonneg`, `dist_eq_norm`, `hasDerivAt_id`, `integral_exp_mul_Ioi`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearPMap.mem_graph`, `LinearPMap.mem_graph_iff`
- Mathlib.MeasureTheory (23): `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_smul`, `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.setIntegral_congr_fun`, `exp_neg_integrableOn_Ioi`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_smul`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ioi`
- Mathlib.Order (19): `Eq.le`, `Filter.Ici_mem_atTop`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_right`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioi_subset_Ici_self`, `Set.mem_uIcc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_of_lt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (21): `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `ContinuousOn.mono`, `ContinuousOn.smul`, `Filter.Tendsto.const_smul`, `Filter.Tendsto.smul`, `Filter.Tendsto.smul_const`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `Iio_mem_nhds`, `Metric.continuousOn_iff`, `Metric.tendsto_nhds`, `Real.dist_eq`, `continuous_id'`, `inter_mem_nhdsWithin`, `nhdsWithin_Ioi_neBot`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_nhds_unique`

The proof also uses 350 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
