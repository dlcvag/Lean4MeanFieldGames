---
note: "BD-Rigid-Zero-Deformation"
lean_digest: "sha256:98952bfe301346f95ab20fe44a8315d3795503e08307ddd888e240954b97014f"
---

<!-- generated:start -->
# Proof of Rigid displacements have zero deformation

The record of the Lean proof of [[BD-Rigid-Zero-Deformation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.deformationVariation_rigid`, in `AnalysisBase.BoundedVariation.DeformationBasic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]
- [[Rigid-Displacement]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_neg_distrib`, `Real.ringHom_apply`, `neg_eq_zero`, `neg_zero`, `one_mul`, `sub_eq_zero_of_eq`, `zero_le`
- Mathlib.Analysis (16): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.clm_apply`, `ContinuousLinearMap.differentiable`, `ContinuousLinearMap.fderiv`, `Differentiable.const_add`, `Differentiable.continuous`, `EuclideanSpace.inner_single_left`, `EuclideanSpace.inner_single_right`, `HasCompactSupport.fderiv_apply`, `PiLp.proj_apply`, `contDiff_infty`, `fderiv_const_add`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (1): `ENNReal.ofReal_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `Continuous.integrable_of_hasCompactSupport`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (2): `iSup_le`, `le_antisymm`
- Mathlib.Topology (4): `Continuous.mul`, `HasCompactSupport.mul_left`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`

The proof also uses 250 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
