---
note: "Relative-Entropy-Power-Identity"
lean_digest: "sha256:170ce318ee117ca13540a0ca08f0a8f946d5e414f842437714aa8630b4750ae1"
---

<!-- generated:start -->
# Proof of Dissipation of power relative entropies for the Fokker–Planck equation

The record of the Lean proof of [[Relative-Entropy-Power-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.relativeEntropy_rpow_integral_identity`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`
- `PDEBase.FokkerPlanck.relativeEntropy_rpow_integral_le`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`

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

- [[Relative-Entropy-Ratio-Equation]]
- [[Torus-C1-Integral-Partial-Derivative-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_mul`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `add_apply`, `div_one`, `div_pos`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_apply`, `sq`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `zero_sub`
- Mathlib.Analysis (46): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffAt.comp_contDiffWithinAt`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.mul`, `ContDiffOn.of_le`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `Differentiable.mul`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.mul`, `DifferentiableWithinAt.hasDerivWithinAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mul`, `HasFDerivAt.fderiv`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `Real.contDiffAt_rpow_const_of_ne`, `Real.hasDerivAt_rpow_const`, `Real.rpow_add`, `UniqueDiffOn.prod`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `fderiv_fun_add`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (25): `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_nonneg`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (18): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 491 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
