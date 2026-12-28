---
note: "Smooth-Cutoff-Scaled-Bounds"
lean_digest: "sha256:f08535551b01c132ccb1c56139170eef7e9129ab7bd60eb925e1d1f8fc8a37fb"
---

<!-- generated:start -->
# Proof of Smooth cutoffs with scaled derivative bounds

The record of the Lean proof of [[Smooth-Cutoff-Scaled-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.exists_contDiff_cutoff_bounds`, in `AnalysisBase.Holder.ParabolicSmoothMul`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Finset.prod_const`, `Finset.prod_nonneg`, `div_one`, `inv_nonneg`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_of_le_one_right`, `mul_one`, `one_mul`, `one_ne_zero`, `pow_le_pow_left₀`
- Mathlib.Analysis (20): `ContDiff.comp`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.le_one`, `ContDiffBump.nonneg`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.iteratedFDeriv_comp_right`, `ContinuousLinearMap.norm_id_le`, `ContinuousMultilinearMap.norm_compContinuousLinearMap_le`, `HasCompactSupport.exists_bound_iteratedFDeriv`, `Real.norm_of_nonneg`, `contDiff_const`, `contDiff_id`, `dist_zero_right`, `iteratedFDeriv_comp_sub`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (1): `Finset.card_fin`
- Mathlib.Order (3): `LT.lt.le`, `le_top`, `ne_of_gt`
- Mathlib.Topology (1): `Metric.mem_closedBall`

The proof also uses 158 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
