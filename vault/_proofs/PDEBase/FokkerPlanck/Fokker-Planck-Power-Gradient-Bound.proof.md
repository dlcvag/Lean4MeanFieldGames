---
note: "Fokker-Planck-Power-Gradient-Bound"
lean_digest: "sha256:f6ec5a44191bd6e6e73950cd47139d2ee36935fb3d2374ee2864eb2bde942ae1"
---

<!-- generated:start -->
# Proof of Gradient bound for powers of a Fokker–Planck solution

The record of the Lean proof of [[Fokker-Planck-Power-Gradient-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_power_gradient_bound`, in `PDEBase.FokkerPlanck.IntegrabilityEstimates`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Fokker-Planck-Entropy-Dissipation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Real.ringHom_apply`, `conj_trivial`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_left`, `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_zero`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (60): `ContDiff.clm_apply`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.rpow_const_of_ne`, `Continuous.norm`, `Continuous.rpow_const`, `ContinuousOn.clm_apply`, `ContinuousOn.norm`, `ContinuousOn.rpow_const`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `EuclideanSpace.norm_sq_eq`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `PiLp.inner_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `RCLike.inner_apply`, `Real.geom_mean_le_arith_mean2_weighted`, `Real.hasDerivAt_rpow_const`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_pos_of_pos`, `UniqueDiffOn.prod`, `UnitAddTorus.integral_preimage`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `deriv_const'`, `deriv_id''`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `real_inner_le_norm`, `toDual_gradient`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (8): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (30): `Bornology.IsBounded.measure_lt_top`, `Continuous.locallyIntegrable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.add`, `IntervalIntegrable.const_mul`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.norm_setIntegral_le_of_norm_le_const`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_const`, `PiLp.volume_preserving_toLp`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_zero`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_max_of_lt_left`, `lt_of_not_ge`, `ne_of_gt`, `sup_of_le_right`
- Mathlib.Topology (30): `Bornology.IsBounded.subset`, `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `Icc_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.continuousOn_iff`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `dist_self`, `isCompact_univ_pi`

The proof also uses 514 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
