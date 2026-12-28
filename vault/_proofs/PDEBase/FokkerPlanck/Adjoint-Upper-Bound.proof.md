---
note: "Adjoint-Upper-Bound"
lean_digest: "sha256:6fd9fca80ec5c61fec882c96e516e791de847c0c22cdb7a1d79bb13a515cd95f"
---

<!-- generated:start -->
# Proof of Upper bound of the nonlinear adjoint method

The record of the Lean proof of [[Adjoint-Upper-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.adjoint_upper_bound`, in `PDEBase.FokkerPlanck.AdjointEstimates.Representation`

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

- Mathlib.Algebra (18): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `FunLike.coe_add`, `FunLike.coe_smul`, `add_le_add_left`, `mul_le_mul_of_nonneg_right`, `neg_eq_zero`, `neg_neg`, `one_ne_zero`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (44): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.mul`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `ContinuousOn.norm`, `DifferentiableWithinAt.hasFDerivWithinAt`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `UniqueDiffOn.prod`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (29): `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_mono_on`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (27): `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.div_const`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `ContinuousOn.sub`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuousOn_finsetSum`, `continuousOn_univ`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 423 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
