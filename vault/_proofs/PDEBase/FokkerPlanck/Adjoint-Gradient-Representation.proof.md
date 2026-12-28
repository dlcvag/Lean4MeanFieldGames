---
note: "Adjoint-Gradient-Representation"
lean_digest: "sha256:66e659160b8ab0581471f0ed2d9dfe061c6df72fca7d6de09d1513e9e1b741b5"
---

<!-- generated:start -->
# Proof of Representation of the gradient by the nonlinear adjoint method

The record of the Lean proof of [[Adjoint-Gradient-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.adjoint_gradient_representation`, in `PDEBase.FokkerPlanck.AdjointEstimates.ConservedQuantities`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Torus-C1-Integral-Partial-Derivative-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.mul_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `FunLike.coe_add`, `FunLike.coe_smul`, `FunLike.coe_sum`, `add_apply`, `neg_eq_zero`, `neg_neg`, `one_ne_zero`, `smul_apply`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (64): `ContDiff.clm_apply`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.prodMk`, `ContDiff.sum`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderivWithin`, `ContDiffOn.mul`, `Continuous.clm_apply`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mul`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.fun_mul`, `HasFDerivAt.fun_sub`, `HasFDerivAt.fun_sum`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsSymmSndFDerivAt.eq`, `UniqueDiffOn.prod`, `contDiffOn_const`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `minSmoothness_of_isRCLikeNormedField`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (25): `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_congr_set`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Ioo`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_rfl`
- Mathlib.Topology (20): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `Icc_mem_nhds`, `Ioo_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`, `prod_mem_nhds`

The proof also uses 410 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
