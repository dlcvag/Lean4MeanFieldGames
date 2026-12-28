---
note: "BV-Rectangle-Traces-C1"
lean_digest: "sha256:57bc5cc44bd97faaedc80b34f03ef10cfb7576830fe22345a2af47d8834ca108"
---

<!-- generated:start -->
# Proof of The BV traces of a C¹ function on a rectangle are its boundary values

The record of the Lean proof of [[BV-Rectangle-Traces-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.rectangle_bv_traces_of_contDiffOn`, in `AnalysisBase.BoundedVariation.RectangleTrace.Traces`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[BV-Rectangle-Derivatives-W11]]
- [[BV-Rectangle-Traces-Gauss-Green]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `add_eq_zero`, `add_zero`, `mul_comm`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (19): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `Continuous.clm_apply`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.mul`, `HasDerivAt.prodMk`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivWithinAt.hasFDerivAt`, `UniqueDiffOn.prod`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `uniqueDiffOn_Icc`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.prod_mono`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.MeasureTheory (23): `ContinuousOn.integrableOn_compact`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.IntegrableOn.eq_1`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.add_apply`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.ae_iff`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.setIntegral_congr_fun`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_zero`
- Mathlib.Order (9): `Disjoint.mono_left`, `Filter.Eventually.mono`, `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `disjoint_compl_left`, `le_rfl`, `lt_irrefl`
- Mathlib.Topology (25): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.mul`, `ContinuousOn.prodMk`, `HasCompactSupport.mul_right`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpen.mem_nhdsSet`, `IsOpen.prod`, `continuousOn_const`, `continuousOn_id`, `continuous_const`, `continuous_id`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isOpen_Ioo`, `subset_closure`

The proof also uses 263 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
