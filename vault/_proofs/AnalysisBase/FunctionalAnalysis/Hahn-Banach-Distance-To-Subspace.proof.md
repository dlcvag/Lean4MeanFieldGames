---
note: "Hahn-Banach-Distance-To-Subspace"
lean_digest: "sha256:a11bb86642c3c8c66793a32fd1687a685f578c523537b0ab47e7ef0f93f467c3"
---

<!-- generated:start -->
# Proof of Quantitative Hahn-Banach Separation at Positive Distance from a Subspace

The record of the Lean proof of [[Hahn-Banach-Distance-To-Subspace]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist`, in `AnalysisBase.FunctionalAnalysis.BanachComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Submodule.zero_mem`, `abs_of_pos`, `div_le_iff₀`, `div_pos`, `inv_mul_cancel₀`, `inv_pos_of_pos`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `map_sub`, `map_zero`, `mul_add`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `neg_neg_of_pos`, `one_div`, `one_mul`, `sub_zero`
- Mathlib.Analysis (11): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `QuotientAddGroup.norm_mk`, `RCLike.norm_ofReal`, `RCLike.ofReal_ne_zero`, `Submodule.Quotient.norm_mk_le`, `dist_eq_norm`, `exists_dual_vector`, `norm_inv`, `norm_mul`, `norm_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `Submodule.Quotient.mk_eq_zero`
- Mathlib.Order (6): `LT.lt.ne'`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`
- Mathlib.Topology (1): `Metric.infDist_lt_iff`

The proof also uses 182 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
