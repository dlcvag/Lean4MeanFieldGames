---
note: "Adjoint-Representation"
lean_digest: "sha256:d132f0d9683f3a1c2967a085e589b95675463378eecf967070a367f73d7daae5"
---

<!-- generated:start -->
# Proof of Representation formula of the nonlinear adjoint method

The record of the Lean proof of [[Adjoint-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.adjoint_representation`, in `PDEBase.FokkerPlanck.AdjointEstimates.Representation`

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

- Mathlib.Algebra (12): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `FunLike.coe_add`, `FunLike.coe_smul`, `neg_eq_zero`, `neg_neg`, `one_ne_zero`, `sq`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (38): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.mul`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mul`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `PiLp.ext`, `UniqueDiffOn.prod`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (24): `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.setIntegral_congr_fun`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_rfl`
- Mathlib.Topology (20): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 389 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
