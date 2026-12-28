---
note: "Cauchy-Existence-Uniqueness-Lipschitz-Data"
lean_digest: "sha256:42ad75abcd5fbcc2ad22a4030afcede9a19e2ef916b38f11a7b8de459193a684"
---

<!-- generated:start -->
# Proof of The Cauchy problem with bounded Lipschitz initial data

The record of the Lean proof of [[Cauchy-Existence-Uniqueness-Lipschitz-Data]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_lipschitz_data`, in `PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData`
- `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz_data`, in `PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Cauchy-Existence-Perron-Given-Constants]]
- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Viscosity-Solution-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_of_nonneg`, `abs_sub_comm`, `abs_sub_le_iff`, `abs_zero`, `add_le_add`, `add_nonneg`, `add_sub_add_right_eq_sub`, `add_zero`, `div_pos`, `half_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_neg_of_pos`, `one_mul`, `sub_add_cancel`, `sub_self`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`
- Mathlib.Analysis (18): `ContDiff.continuous`, `ContDiff.of_le`, `ContDiffBump.contDiff_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `HasCompactSupport.contDiff_convolution_left`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_self_sub_left`, `dist_zero_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_fderiv_le_of_lipschitz`, `norm_mul`, `norm_nonneg`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.MeasureTheory (10): `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.norm_integral_le_integral_norm`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.Ioi_subset_Ici_self`, `Set.Ioo_subset_Ioi_self`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (57): `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.mul`, `Continuous.sub`, `ContinuousOn.continuousAt`, `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.sub`, `HasCompactSupport.mul_right`, `Icc_mem_nhds`, `IsCompact.of_isClosed_subset`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.continuousOn_iff`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `Metric.cauchySeq_iff`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isBounded_closedBall`, `Metric.isOpen_ball`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendstoUniformly_iff`, `Metric.tendsto_atTop`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoUniformly.tendstoLocallyUniformly`, `TendstoUniformlyOn.mono`, `TendstoUniformlyOn.tendstoLocallyUniformlyOn`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_self`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto'`, `le_of_tendsto_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `prod_mem_nhds`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tsupport.eq_1`

The proof also uses 376 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
