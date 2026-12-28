---
note: "Semigroup-Generator-Dense-And-Closed"
lean_digest: "sha256:e27702c769d6fdc318bc1beaf9286b7b6f7ed5bc726ce8b64894fcf1fc86d46e"
---

<!-- generated:start -->
# Proof of Density and closedness of a semigroup generator

The record of the Lean proof of [[Semigroup-Generator-Dense-And-Closed]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.semigroupGenerator_dense_and_isClosed`, in `AnalysisBase.TimeSpaces.SemigroupGenerator`

## Prerequisites

### Used in the statement

- [[C0-Semigroup]]
- [[Contraction-Semigroup]]
- [[Semigroup-Generator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Contraction-Semigroup-Differential-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Submodule.smul_mem`, `abs_of_pos`, `add_comm`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `half_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_smul_smul₀`, `lt_add_of_pos_right`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `neg_zero`, `one_mul`, `smul_sub`, `sub_add_cancel`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (7): `ContinuousLinearMap.le_opNorm`, `Real.norm_of_nonneg`, `dist_eq_norm`, `norm_nonneg`, `norm_smul`, `tendsto_norm_zero`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (2): `LinearPMap.mem_domain_of_mem_graph`, `LinearPMap.mem_graph_iff`
- Mathlib.MeasureTheory (10): `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousOn.intervalIntegrable`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (17): `Eq.le`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Ici_self`, `Set.mem_uIcc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_of_lt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (24): `Continuous.const_add`, `Continuous.tendsto`, `ContinuousOn.mono`, `Filter.Tendsto.add_const`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `Iio_mem_nhds`, `IsSeqClosed.isClosed`, `Metric.continuousOn_iff`, `Metric.tendsto_nhds`, `Real.dist_eq`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `eventually_nhdsWithin_of_forall`, `inter_mem_nhdsWithin`, `mem_closure_of_tendsto`, `nhdsWithin_Ioi_neBot`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `squeeze_zero`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`

The proof also uses 291 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
