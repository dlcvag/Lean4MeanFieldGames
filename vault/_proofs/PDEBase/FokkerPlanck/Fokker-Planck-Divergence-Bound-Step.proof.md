---
note: "Fokker-Planck-Divergence-Bound-Step"
lean_digest: "sha256:178ae71a24237b2a103c9897d69c716a512bbd7b9aa8c35bfb08d7282c821a06"
---

<!-- generated:start -->
# Proof of One step of the divergence iteration for the Fokker–Planck equation

The record of the Lean proof of [[Fokker-Planck-Divergence-Bound-Step]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_divergence_bound_step`, in `PDEBase.FokkerPlanck.DivergenceBound`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Fokker-Planck-Divergence-Holder-Step]]
- [[Fokker-Planck-Divergence-Power-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Finset.sum_congr`, `add_pos'`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_eq_mul`, `sq`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_zero`, `two_pos`
- Mathlib.Analysis (31): `ContDiff.continuous`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `Continuous.rpow_const`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasDerivWithinAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `IsCompact.exists_bound_of_continuousOn`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.sq_sqrt`, `Real.sqrt_eq_rpow`, `Real.sqrt_pos`, `UniqueDiffOn.prod`, `enorm_ne_top`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (30): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.continuousWithinAt_of_dominated`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `PiLp.volume_preserving_toLp`, `Real.volume_Ioc`, `Real.volume_real_Ioc_of_le`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc_right`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (27): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.congr`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `ContinuousWithinAt.comp`, `ContinuousWithinAt.prodMk`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuousOn_finsetSum`, `continuousWithinAt_const`, `continuousWithinAt_id`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `eventually_nhdsWithin_of_forall`, `isCompact_univ_pi`

The proof also uses 460 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
