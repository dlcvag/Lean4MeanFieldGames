---
note: "Vector-Riesz-Representation"
lean_digest: "sha256:fce94c06db87d2853c14b43fba7e95580ad137bdd24cf8f2cd2b258d1470a531"
---

<!-- generated:start -->
# Proof of Riesz representation of functionals on bounded continuous vector fields

The record of the Lean proof of [[Vector-Riesz-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.vector_riesz_representation`, in `AnalysisBase.FunctionalAnalysis.VectorRiesz`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `AddHom.mk.congr_simp`, `LinearEquiv.ofInjective_symm_apply`, `LinearEquiv.symm_apply_apply`, `LinearMap.mk.congr_simp`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_comm`, `add_le_add`, `add_le_add_left`, `add_nonneg`, `add_smul`, `add_zero`, `div_one`, `inv_mul_cancel₀`, `map_add`, `map_zero`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_le_abs`, `neg_le_iff_add_nonneg`, `one_mul`, `one_ne_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (28): `Continuous.inner`, `ContinuousLinearMap.le_opNorm`, `EuclideanSpace.inner_single_left`, `EuclideanSpace.inner_single_right`, `PiLp.ext`, `PiLp.norm_single`, `Real.norm_eq_abs`, `abs_norm`, `dist_zero_right`, `inner_add_left`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `inner_zero_left`, `inner_zero_right`, `norm_add_le`, `norm_inner_le_norm`, `norm_inv`, `norm_mul`, `norm_ne_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_zero`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `riesz_extension`
- Mathlib.Basic (3): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_lt_top`
- Mathlib.Data (3): `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (41): `BoundedContinuousFunction.integrable`, `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousLinearMap.integral_comp_comm`, `IsOpen.measure_eq_iSup_isCompact`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_smul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.induction`, `MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure`, `MeasureTheory.SimpleFunc.norm_approxOn_zero_le`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.VectorMeasure.integral_fun_add`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_map`, `MeasureTheory.VectorMeasure.tendsto_integral_of_dominated_convergence`, `MeasureTheory.VectorMeasure.variation_map_le`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_smul`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.withDensity_apply`, `MeasureTheory.withDensity_mono`, `MeasureTheory.withDensity_one`, `MeasureTheory.withDensityᵥ_apply`, `RealRMK.integral_rieszMeasure`, `RealRMK.rieszMeasure_le_of_eq_one`, `measurable_fst`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `iSup_le`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (28): `BoundedContinuousFunction.const_apply`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.ext`, `BoundedContinuousFunction.neg_norm_le_apply`, `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le`, `BoundedContinuousFunction.ofNormedAddCommGroup.congr_simp`, `CompactlySupportedContinuousMap.mk.congr_simp`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp'`, `Continuous.fst`, `Continuous.snd`, `Filter.Tendsto.smul_const`, `HasCompactSupport.intro`, `IsClosed.closure_eq`, `IsCompact.prod`, `Metric.mem_closedBall`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `continuous_subtype_val`, `dist_self`, `exists_continuousMap_one_of_isCompact_subset_isOpen`, `image_eq_zero_of_notMem_tsupport`, `isCompact_univ`, `isOpen_univ`, `tendsto_nhds_unique`

The proof also uses 450 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
