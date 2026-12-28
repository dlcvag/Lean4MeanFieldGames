---
note: "Hilbert-Schmidt-Abstract-Compact"
lean_digest: "sha256:ea7461f4690e6c2cb2d8e7b08108273aa816226d59e039f575ab81a592c1aeca"
---

<!-- generated:start -->
# Proof of Compactness of Hilbert-Schmidt operators

The record of the Lean proof of [[Hilbert-Schmidt-Abstract-Compact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isCompactOperator_of_summable_norm_sq_hilbertBasis`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_sdiff_eq_sub`, `Submodule.sum_mem`, `mul_comm`, `mul_le_mul`, `sq_abs`, `sq_nonneg`, `sub_apply`, `sub_le_sub_right`, `sub_self`, `sum_apply`
- Mathlib.Analysis (20): `ContinuousLinearMap.opNorm_le_bound`, `Filter.Tendsto.norm`, `HilbertBasis.hasSum_repr`, `HilbertBasis.orthonormal`, `HilbertBasis.repr_apply_apply`, `IsCompactOperator.clm_comp`, `Orthonormal.sum_inner_products_le`, `Real.continuous_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `Real.sqrt_zero`, `Real.sum_mul_le_sqrt_mul_sqrt`, `isCompactOperator_of_locallyCompactSpace_dom`, `isCompactOperator_of_tendsto`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_sum_le`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`
- Mathlib.Topology (9): `Continuous.tendsto`, `ContinuousLinearMap.hasSum`, `Filter.Tendsto.sub`, `Summable.hasSum`, `Summable.sum_le_tsum`, `SummationFilter.unconditional_filter`, `le_of_tendsto`, `squeeze_zero`, `tendsto_const_nhds`

The proof also uses 174 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
