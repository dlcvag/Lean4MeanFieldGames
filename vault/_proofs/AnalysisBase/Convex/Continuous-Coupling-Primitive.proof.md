---
note: "Continuous-Coupling-Primitive"
lean_digest: "sha256:edc1118c7fa8939aeaec0e59e165f2b915cce09ddd10039ec99ceb8be9bd016a"
---

<!-- generated:start -->
# Proof of Joint continuity of the coupling primitive

The record of the Lean proof of [[Continuous-Coupling-Primitive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.continuous_coupling_primitive`, in `AnalysisBase.Convex.CouplingPrimitive`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `abs_le`, `abs_of_nonneg`, `add_sub_cancel_right`, `inv_nonneg`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `sub_zero`, `zero_lt_one`
- Mathlib.Analysis (6): `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `dist_eq_norm`, `enorm_ne_top`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.MeasureTheory (14): `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.continuous_parametric_primitive_of_continuous`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_same`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ioo`, `measure_Ioo_lt_top`
- Mathlib.Order (22): `Filter.Eventually.frequently`, `Filter.Eventually.mono`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_max_left`, `le_min`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `min_le_left`
- Mathlib.Topology (19): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.prodMk`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `Filter.Tendsto.mul`, `Iio_mem_nhds`, `Ioo_mem_nhdsGT`, `Metric.tendstoUniformlyOn_iff`, `TendstoUniformlyOn.continuousOn`, `continuousWithinAt_id`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `self_mem_nhdsWithin`, `tendsto_const_nhds`

The proof also uses 238 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
