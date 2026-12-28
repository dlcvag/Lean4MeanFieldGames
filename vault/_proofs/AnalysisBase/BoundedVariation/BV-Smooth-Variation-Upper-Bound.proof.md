---
note: "BV-Smooth-Variation-Upper-Bound"
lean_digest: "sha256:dc1b96d79ccfe6f9d8047a85097c9113813022a1c67092d417064d18c70c079f"
---

<!-- generated:start -->
# Proof of Upper bound for the variation of a C1 function

The record of the Lean proof of [[BV-Smooth-Variation-Upper-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_le_lintegral_fderiv_norm`, in `AnalysisBase.BoundedVariation.VariationDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `map_sum`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_le_abs`
- Mathlib.Analysis (19): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderiv_of_isOpen`, `ContDiffOn.differentiableOn`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.differentiableAt`, `EuclideanSpace.basisFun_apply`, `HasCompactSupport.fderiv_apply`, `OrthonormalBasis.sum_repr`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `norm_nonneg`, `ofReal_norm`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (1): `ENNReal.ofReal_le_ofReal`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (5): `Continuous.integrable_of_hasCompactSupport`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.lintegral_mono`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (3): `LE.le.trans`, `LE.le.trans_eq`, `iSup_le`
- Mathlib.Topology (11): `Continuous.continuousOn`, `ContinuousOn.continuous_of_tsupport_subset`, `ContinuousOn.mul`, `HasCompactSupport.comp_left`, `HasCompactSupport.mul_left`, `IsOpen.mem_nhds`, `continuousOn_const`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `tsupport_comp_subset`, `tsupport_mul_subset_right`

The proof also uses 158 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
