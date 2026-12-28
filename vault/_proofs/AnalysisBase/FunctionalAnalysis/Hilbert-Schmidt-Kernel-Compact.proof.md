---
note: "Hilbert-Schmidt-Kernel-Compact"
lean_digest: "sha256:0dfc58dfc27ab8c4e4b68ccb7946bb2d7d13c2d2e7eb510efcf5dc98a4542524"
---

<!-- generated:start -->
# Proof of Compactness of Hilbert-Schmidt Integral Operators Between Sigma-Finite Spaces

The record of the Lean proof of [[Hilbert-Schmidt-Kernel-Compact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isCompactOperator`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Hilbert-Schmidt-Integral-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_sdiff_eq_sub`, `FunLike.coe_sum`, `Submodule.sum_mem`, `mul_comm`, `mul_le_mul`, `sq_nonneg`, `sub_apply`, `sub_le_sub_right`, `sub_self`
- Mathlib.Analysis (23): `ContinuousLinearMap.opNorm_le_bound`, `Filter.Tendsto.norm`, `HilbertBasis.hasSum_repr`, `HilbertBasis.orthonormal`, `HilbertBasis.repr_apply_apply`, `IsCompactOperator.clm_comp`, `Orthonormal.sum_inner_products_le`, `RCLike.norm_conj`, `Real.continuous_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `Real.sqrt_zero`, `Real.sum_mul_le_sqrt_mul_sqrt`, `exists_hilbertBasis`, `inner_conj_symm`, `isCompactOperator_of_locallyCompactSpace_dom`, `isCompactOperator_of_tendsto`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_sum_le`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (9): `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_prod`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`
- Mathlib.Topology (10): `Continuous.tendsto`, `ContinuousLinearMap.hasSum`, `Filter.Tendsto.sub`, `Summable.hasSum`, `Summable.sum_le_tsum`, `SummationFilter.unconditional_filter`, `le_of_tendsto`, `squeeze_zero`, `summable_of_sum_le`, `tendsto_const_nhds`

The proof also uses 207 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
