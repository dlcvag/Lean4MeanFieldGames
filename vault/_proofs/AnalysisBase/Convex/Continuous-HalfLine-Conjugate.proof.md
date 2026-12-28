---
note: "Continuous-HalfLine-Conjugate"
lean_digest: "sha256:d3c5f1b0d5e042d2d835aa0da2c41a0e09997e33741e4ab0c2981516773025eb"
---

<!-- generated:start -->
# Proof of Joint continuity of a half-line conjugate

The record of the Lean proof of [[Continuous-HalfLine-Conjugate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.continuous_halfLine_conjugate`, in `AnalysisBase.Convex.CouplingPrimitive`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_nonneg`, `abs_of_nonneg`, `div_one`, `inv_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_apply`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_pos`, `zero_lt_one`
- Mathlib.Analysis (4): `Real.rpow_add_one`, `dist_zero_right`, `norm_nonneg`, `tendsto_rpow_atTop`
- Mathlib.Data (7): `EReal.coe_le_coe_iff`, `EReal.coe_ne_top`, `EReal.sub_top`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop_atTop`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LT.lt.le`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (21): `Continuous.abs`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousAt.congr_of_eventuallyEq`, `ContinuousOn.comp_continuous`, `IsCompact.continuous_sSup`, `IsCompact.exists_isMaxOn`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_self`, `gt_mem_nhds`, `lt_mem_nhds`

The proof also uses 268 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
