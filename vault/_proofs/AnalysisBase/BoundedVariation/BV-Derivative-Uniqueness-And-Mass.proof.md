---
note: "BV-Derivative-Uniqueness-And-Mass"
lean_digest: "sha256:1cc23c7df9df28d3e3d496dce6dd10af4e95499b145d08491a5356b47fb2f0c8"
---

<!-- generated:start -->
# Proof of Uniqueness and mass of the BV derivative

The record of the Lean proof of [[BV-Derivative-Uniqueness-And-Mass]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.gradient_unique_mass`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BV-Derivative]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[BV-Variation-Bounded-By-Derivative-Mass]]
- [[BV-Membership-Of-Finite-Derivative]]
- [[BV-Derivative-Uniqueness]]
- [[Vector-Riesz-Representation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Real.ringHom_apply`, `abs_le`, `add_apply`, `div_one`, `map_neg`, `mul_add`, `mul_comm`, `mul_left_comm`, `mul_neg`, `mul_one`, `neg_add`, `neg_neg`, `neg_one_mul`, `neg_one_smul`, `one_pos`, `smul_apply`, `zero_apply`
- Mathlib.Analysis (24): `Bornology.IsBounded.exists_norm_le`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.smul`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `HasCompactSupport.fderiv_apply`, `LinearMap.bound_of_ball_bound'`, `LinearMap.mkContinuous_norm_le`, `PiLp.single_eq_of_ne'`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `contDiff_const`, `dist_zero_right`, `exists_extension_norm_eq`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `norm_neg`
- Mathlib.Basic (3): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.mem_range_self`, `Set.subset_univ`, `Set.union_subset`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (15): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_neg`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.ne`, `Set.compl_inter_self`, `le_antisymm`, `le_iSup`, `le_of_not_gt`
- Mathlib.Topology (18): `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.smul`, `HasCompactSupport.add`, `HasCompactSupport.comp_left`, `HasCompactSupport.isCompact_range`, `HasCompactSupport.neg`, `HasCompactSupport.smul_left`, `HasCompactSupport.smul_right`, `HasCompactSupport.zero`, `IsCompact.isBounded`, `Metric.mem_closedBall`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `tsupport_add`, `tsupport_fun_neg`, `tsupport_smul_subset_left`, `tsupport_smul_subset_right`, `tsupport_zero`

The proof also uses 354 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
