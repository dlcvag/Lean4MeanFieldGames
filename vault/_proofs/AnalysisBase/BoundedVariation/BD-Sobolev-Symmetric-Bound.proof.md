---
note: "BD-Sobolev-Symmetric-Bound"
lean_digest: "sha256:bad0f9b840d07add8da1a10d148889f6f2c724893f999f47037ab8273fef4a00"
---

<!-- generated:start -->
# Proof of Total deformation of a Sobolev field is bounded by its symmetric gradient

The record of the Lean proof of [[BD-Sobolev-Symmetric-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_sym`, in `AnalysisBase.BoundedVariation.DeformationBasic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BD-Derivative]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_neg_distrib`, `Finset.sum_product`, `abs_le`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_mul`, `neg_sq`
- Mathlib.Analysis (11): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `HasCompactSupport.fderiv_apply`, `Real.enorm_eq_ofReal_abs`, `Real.sqrt_le_one`, `Real.sqrt_nonneg`, `Real.sum_mul_le_sqrt_mul_sqrt`, `contDiff_infty`, `enorm_neg`
- Mathlib.Basic (1): `ENNReal.ofReal_le_ofReal`
- Mathlib.Data (3): `Finset.univ_product_univ`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (9): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.integrable_comp`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.ae_of_all`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.lintegral_mono`
- Mathlib.Order (2): `iSup_le`, `le_of_not_gt`
- Mathlib.Topology (1): `continuous_const`

The proof also uses 240 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
