---
note: "Convolution-Adjoint-Identity"
lean_digest: "sha256:dbc15ae239f61ac5c370a7922a30d202bec563c14e33353d5aff67e8ce086434"
---

<!-- generated:start -->
# Proof of Convolution Adjoint Identity

The record of the Lean proof of [[Convolution-Adjoint-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integral_convolution_mul`, in `AnalysisBase.Lp.ConvolutionSupport`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Young-Convolution-Euclidean]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `inv_one`, `mul_comm`, `neg_sub`
- Mathlib.Analysis (6): `MeasureTheory.AEStronglyMeasurable.convolution_integrand`, `MeasureTheory.AEStronglyMeasurable.convolution_integrand_snd`, `MeasureTheory.ConvolutionExistsAt.integrable_swap`, `MeasureTheory.convolution_eq_swap`, `MeasureTheory.convolution_lsmul_swap`, `norm_mul`
- Mathlib.Basic (1): `ENNReal.HolderTriple.le`
- Mathlib.MeasureTheory (15): `MeasureTheory.AEStronglyMeasurable.comp_fst`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.mul_const`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.comp_neg`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.norm`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`

The proof also uses 181 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
