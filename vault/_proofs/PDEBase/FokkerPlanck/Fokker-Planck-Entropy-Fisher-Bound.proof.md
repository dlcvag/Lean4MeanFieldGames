---
note: "Fokker-Planck-Entropy-Fisher-Bound"
lean_digest: "sha256:ead35e95d4e3accf1b95243351ddf95a633ea21c8899831f3db3062518197d93"
---

<!-- generated:start -->
# Proof of Entropy and Fisher information bound for the Fokker–Planck equation

The record of the Lean proof of [[Fokker-Planck-Entropy-Fisher-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_entropy_fisher_bound`, in `PDEBase.FokkerPlanck.IntegrabilityEstimates`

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

- [[Fokker-Planck-Log-Entropy-Dissipation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `div_one`, `even_two_mul`, `half_pos`, `mul_ne_zero`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sq_abs`, `sub_eq_zero_of_eq`, `two_ne_zero`, `zero_add`
- Mathlib.Analysis (39): `ContDiff.clm_apply`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.fderiv_right`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `Continuous.norm`, `ContinuousOn.clm_apply`, `ContinuousOn.norm`, `DifferentiableWithinAt.hasDerivWithinAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `EuclideanSpace.norm_sq_eq`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `PiLp.inner_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.sqrt_sq`, `UniqueDiffOn.prod`, `UnitAddTorus.integral_preimage`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `norm_nonneg`, `toDual_gradient`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (8): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (23): `Bornology.IsBounded.measure_lt_top`, `Continuous.locallyIntegrable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_sub`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.norm_setIntegral_le_of_norm_le_const`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_const`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`
- Mathlib.Order (8): `LE.le.trans`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`, `sup_of_le_right`
- Mathlib.Topology (30): `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.div`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.continuousOn_iff`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `dist_self`, `isCompact_univ_pi`

The proof also uses 473 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
