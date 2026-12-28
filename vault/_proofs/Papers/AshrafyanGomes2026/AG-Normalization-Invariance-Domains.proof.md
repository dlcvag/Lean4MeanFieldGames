---
note: "AG-Normalization-Invariance-Domains"
lean_digest: "sha256:949e0a3987ba0c5c4341195c29b58a2fc26686da11efc8badcb86c133202e9a5"
---

<!-- generated:start -->
# Proof of Invariance under the normalization on any domain (equation 4.16)

The record of the Lean proof of [[AG-Normalization-Invariance-Domains]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.normalization_invariance`, in `Papers.AshrafyanGomes2026.KernelProjection`
- `CrowdCollision.normalization_energy`, in `Papers.AshrafyanGomes2026.KernelProjection`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Density]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-A]]
- [[AG-TD2-Variation]]
- [[AG-Class-B]]
- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-Disk-Projection]]
- [[AG-Kernel-Projection]]

### Used only in the proof

- [[Notation]]
- [[AG-Kernel-Polynomial]]
- [[AG-TD2-Vanishes]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Function.mem_support`, `Function.support_fun_zero`, `Function.support_mul_subset_right`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_nonpos_iff`, `abs_of_nonneg`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_le_add`, `add_mul`, `add_nonneg`, `add_zero`, `div_eq_zero_iff`, `div_lt_iff_of_neg`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_pos`, `exists_nat_gt`, `mul_comm`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_div`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `one_mul`, `pow_one`, `pow_pos`, `smul_apply`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_pow`
- Mathlib.Analysis (63): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fst`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.pow`, `ContDiff.snd`, `ContDiff.sub`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `Differentiable.add_const`, `Differentiable.const_mul`, `Differentiable.fst`, `Differentiable.fun_add`, `Differentiable.fun_pow`, `Differentiable.snd`, `DifferentiableAt.add_const`, `DifferentiableAt.const_mul`, `DifferentiableAt.fst`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.snd`, `Filter.EventuallyEq.deriv_eq`, `HasCompactSupport.fderiv_apply`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.mul`, `HasDerivAt.pow`, `HasDerivAt.prodMk`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.norm_eq_abs`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `contDiff_const`, `contDiff_id`, `contDiff_infty_iff_fderiv`, `deriv_const'`, `differentiableAt_id`, `differentiable_id`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `hasDerivAt_const`, `hasDerivAt_id`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `support_fderiv_subset`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (1): `not_and_or`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_setOf_eq`, `Set.mem_union`, `Set.union_subset`
- Mathlib.MeasureTheory (33): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `ContinuousOn.integrableOn_compact`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_pos_iff_support_of_nonneg_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_mono`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.tendsto_integral_of_dominated_convergence`
- Mathlib.Order (21): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `iSup_congr`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_le`, `not_le`
- Mathlib.Topology (47): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousLinearMap.smul_apply`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `HasCompactSupport.add`, `HasCompactSupport.intro`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.sub`, `HasCompactSupport.zero`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.closure_eq`, `IsClosed.union`, `Metric.isBounded_closedBall`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.mem_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `closure_minimal`, `closure_mono`, `continuous_add`, `continuous_const`, `continuous_id`, `continuous_id'`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `isClosed_le`, `isClosed_tsupport`, `isOpen_lt`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 476 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
