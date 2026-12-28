---
note: "AG-Energy-Reading"
lean_digest: "sha256:0021e94c2942d5e4c34420bf49903ea939c7e6fd5065b36bb67c8f98fea6b52a"
---

<!-- generated:start -->
# Proof of Two readings of the relaxed energy (Section 5.1)

The record of the Lean proof of [[AG-Energy-Reading]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.energyB_eq_energyA`, in `Papers.AshrafyanGomes2026.RelaxedEnergy`
- `CrowdCollision.representsTD2_iff`, in `Papers.AshrafyanGomes2026.RelaxedEnergy`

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
- [[AG-Plane]]
- [[AG-TD2-Measure]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Vector-Measure-Fundamental-Lemma]]
- [[Vector-Riesz-Representation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Fin.sum_univ_two`, `Finset.sum_congr`, `Function.support_fun_zero`, `Function.support_mul_subset_right`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_le_of_sq_le_sq`, `add_apply`, `add_le_add`, `add_smul`, `add_zero`, `div_one`, `inv_pos_of_pos`, `le_abs_self`, `map_neg`, `mul_add`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_mul`, `one_mul`, `one_pos`, `one_pow`, `pow_le_one₀`, `smul_apply`, `sq_abs`, `sub_eq_add_neg`, `sub_eq_zero`, `sum_apply`, `zero_add`, `zero_le`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (32): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.bounded_above_of_compact_support`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearMap.le_opNorm`, `EuclideanSpace.norm_sq_eq`, `HasCompactSupport.fderiv_apply`, `LinearMap.bound_of_ball_bound'`, `LinearMap.mkContinuous_norm_le`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.sqrt_sq`, `abs_norm`, `contDiff_const`, `contDiff_infty_iff_fderiv`, `dist_zero_right`, `exists_extension_norm_eq`, `fderiv_const_mul`, `fderiv_fun_add`, `norm_innerSL_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (4): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`
- Mathlib.Data (9): `Matrix.cons_val_fin_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.ext`, `Set.mem_union`, `Set.mem_univ`, `Set.preimage_compl`, `Set.subset_univ`, `Set.union_subset`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (61): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.integral_comp_comm`, `IsOpen.measurableSet`, `MeasurableEquiv.measurable`, `MeasurableSet.compl`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_smul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.smul_const`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.induction`, `MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure`, `MeasureTheory.SimpleFunc.norm_approxOn_zero_le`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp`, `MeasureTheory.VectorMeasure.integral_finsetSum_cbm`, `MeasureTheory.VectorMeasure.integral_fun_add`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_map_equiv`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_zero`, `MeasureTheory.VectorMeasure.map_apply`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.VectorMeasure.tendsto_integral_of_dominated_convergence`, `MeasureTheory.VectorMeasure.variation_map_le`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.VectorMeasure.variation_sub_le`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_smul`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setLIntegral_measure_zero`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.withDensity_apply`, `MeasureTheory.withDensityᵥ_apply`
- Mathlib.Order (13): `Eq.le`, `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.ne`, `Set.compl_inter_self`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`
- Mathlib.Topology (28): `BoundedContinuousFunction.ext`, `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le`, `Continuous.comp'`, `Continuous.fun_smul`, `Continuous.prodMk`, `Continuous.smul`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.symm_apply_apply`, `ContinuousLinearMap.ext`, `Filter.Tendsto.smul_const`, `HasCompactSupport.add`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mul_left`, `HasCompactSupport.smul_right`, `HasCompactSupport.zero`, `IsClosed.closure_eq`, `IsClosed.union`, `IsOpen.preimage`, `Metric.mem_closedBall`, `closure_minimal`, `closure_mono`, `continuous_add`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `tendsto_nhds_unique`, `tsupport_comp_subset_preimage`

The proof also uses 484 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
