---
note: "BV-Loc-Gradient-Agreement"
lean_digest: "sha256:3026dd4eef766ced2598b1dee38c1f1c5c05ff1d00079d15b66f62702952428a"
---

<!-- generated:start -->
# Proof of The measure of the structure theorem is the finite BV gradient on open sets of finite mass

The record of the Lean proof of [[BV-Loc-Gradient-Agreement]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bvLoc_hasBVGradient`, in `AnalysisBase.BoundedVariation.StructureTheorem`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BV-Derivative]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Finset.sum_eq_single`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_le_add`, `add_smul`, `mul_le_mul_of_nonneg_right`, `mul_one`, `one_mul`, `one_ne_zero`, `one_smul`, `zero_apply`, `zero_smul`
- Mathlib.Analysis (19): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.smul`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `EuclideanSpace.inner_single_left`, `HasCompactSupport.fderiv_apply`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `contDiff_const`, `fderiv_fun_const`, `inner_smul_left`, `inner_zero_left`, `norm_nonneg`, `norm_smul`, `ofReal_norm`, `support_fderiv_subset`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (39): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.integral_comp_comm`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_smul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.induction`, `MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure`, `MeasureTheory.SimpleFunc.norm_approxOn_zero_le`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.VectorMeasure.integral_fun_add`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.tendsto_integral_of_dominated_convergence`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_smul`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.measure_empty`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.withDensity_congr_ae`, `MeasureTheory.withDensity_const`, `MeasureTheory.withDensityᵥ_apply`
- Mathlib.Order (6): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `Set.compl_inter_self`
- Mathlib.Topology (7): `Filter.Tendsto.smul_const`, `HasCompactSupport.smul_right`, `IsClosed.closure_eq`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `tendsto_nhds_unique`, `tsupport_smul_subset_left`

The proof also uses 256 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
