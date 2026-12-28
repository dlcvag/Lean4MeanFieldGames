---
note: "Hilbert-Schmidt-Compact"
lean_digest: "sha256:b40e22427fd5dd3b9deadefc09d88077cffe1a386643ce03119ffaf6f5463acc"
---

<!-- generated:start -->
# Proof of Compactness of Hilbert-Schmidt Integral Operators

The record of the Lean proof of [[Hilbert-Schmidt-Compact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.hilbertSchmidt_integralOperator_isCompactOperator`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Hilbert-Schmidt-Abstract-Compact]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Finset.sum_congr`, `Pi.add_apply`, `Pi.smul_apply`, `Real.ringHom_apply`, `abs_le_of_sq_le_sq'`, `abs_mul_abs_self`, `abs_nonneg`, `mul_comm`, `mul_nonneg`, `mul_pow`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq`, `sq_abs`, `sq_nonneg`
- Mathlib.Analysis (12): `HilbertBasis.orthonormal`, `LinearMap.mkContinuous_norm_le`, `Orthonormal.sum_inner_products_le`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `abs_real_inner_le_norm`, `exists_hilbertBasis`, `inner_add_left`, `inner_self_eq_norm_sq_to_K`, `norm_nonneg`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.MeasureTheory (24): `MeasureTheory.AEStronglyMeasurable.comp_snd`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.prodMk_left`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.prod_right_ae`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.ext_iff`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_prod`, `MeasureTheory.memLp_two_iff_integrable_sq`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (1): `summable_of_sum_le`

The proof also uses 157 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
