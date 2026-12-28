---
note: "Continuous-Conjugate"
lean_digest: "sha256:9ce53a683bd4869a02d68f33899c0749ccc6a7be345be133ed638390b92637c3"
---

<!-- generated:start -->
# Proof of Joint continuity of a finite-dimensional conjugate

The record of the Lean proof of [[Continuous-Conjugate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.continuous_conjugate`, in `AnalysisBase.Convex.ConjugateOptimizer`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `div_one`, `inv_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_pos`, `zero_lt_one`
- Mathlib.Analysis (7): `Continuous.inner`, `Continuous.norm`, `Real.rpow_add_one`, `dist_zero_right`, `norm_nonneg`, `real_inner_le_norm`, `tendsto_rpow_atTop`
- Mathlib.Data (5): `EReal.coe_le_coe_iff`, `EReal.coe_ne_top`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop_atTop`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LT.lt.le`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (18): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousAt.congr_of_eventuallyEq`, `IsCompact.continuous_sSup`, `IsCompact.exists_isMaxOn`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_self`, `gt_mem_nhds`, `lt_mem_nhds`

The proof also uses 280 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
