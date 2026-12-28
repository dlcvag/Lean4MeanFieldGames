---
note: "Torus-Ladyzhenskaya-Inequality"
lean_digest: "sha256:9bfe4c4af00c72bc8679befa12324cbf48a5122ae74363d02faf3efa92d01d65"
---

<!-- generated:start -->
# Proof of Ladyzhenskaya's inequality on the unit cell, and the one-dimensional L^6 bound

The record of the Lean proof of [[Torus-Ladyzhenskaya-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.integral_abs_pow_six_le`, in `AnalysisBase.Sobolev.TorusLadyzhenskaya`
- `AnalysisBase.Sobolev.integral_abs_pow_four_le_euclideanCell`, in `AnalysisBase.Sobolev.TorusLadyzhenskaya`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Matrix.finZeroElim_eq_zero`, `Matrix.zero_empty`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `add_zero`, `div_le_iff₀'`, `div_one`, `le_abs_self`, `mul_le_mul`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `two_pos`, `zero_add`, `zero_le_one`, `zero_sub`
- Mathlib.Analysis (18): `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.clm_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.continuousAt`, `HasDerivAt.pow`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `hasDerivAt_id'`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (13): `Matrix.Fin.cons_vecCons`, `Matrix.Fin.cons_vecEmpty`, `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_setOf_eq`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (38): `Continuous.integrableOn_Ioc`, `Continuous.intervalIntegrable`, `ContinuousOn.integrableOn_compact`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `IntervalIntegrable.add`, `MeasurableEquiv.finTwoArrow_symm_apply`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.trans_apply`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.volume_preserving_finTwoArrow`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.abs_integral_le_integral_abs`, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_mul_const`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_symm`, `measurableSet_Ioc`
- Mathlib.Order (10): `Filter.Eventually.of_forall`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `Set.Ioc_subset_Icc_self`, `le_of_not_gt`, `le_rfl`, `le_total`, `ne_of_gt`
- Mathlib.Topology (22): `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_smul`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.snd`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.prod`, `continuous_add`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_swap`, `isCompact_univ_pi`

The proof also uses 463 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
