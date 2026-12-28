---
note: "Isometry-Spectrum-Closed-Disc"
lean_digest: "sha256:0aaaff48cf70135d7c61f6aa216b8076b9f8749e13b0ef5aab4e62b90f36c974"
---

<!-- generated:start -->
# Proof of Spectrum of a non-surjective complex linear isometry is the closed unit disc

The record of the Lean proof of [[Isometry-Spectrum-Closed-Disc]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.spectrum_eq_closedBall_of_isometry`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Algebra.algebraMap_eq_smul_one`, `IsUnit.neg_iff`, `add_zero`, `inv_anti₀`, `inv_inv`, `inv_mul_eq_div`, `inv_nonneg`, `le_div_iff₀`, `mul_inv_cancel`, `mul_le_mul_of_nonneg_left`, `neg_zero`, `one_apply_eq_self`, `one_mul`, `one_ne_zero`, `smul_apply`, `spectrum.mem_iff`, `sub_apply`, `sub_smul`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (19): `ContinuousLinearMap.isUnit_iff_bijective`, `ContinuousLinearMap.norm_id_le`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_smul_le`, `Convex.isPreconnected`, `Units.norm_pos`, `Units.val_add`, `closure_ball`, `convex_ball`, `dist_eq_norm`, `dist_zero_right`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_norm_le`, `norm_sub_rev`, `spectrum.isClosed`, `spectrum.norm_le_norm_of_mem`
- Mathlib.Basic (1): `not_nontrivial_iff_subsingleton`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`
- Mathlib.Order (4): `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (6): `Metric.mem_closure_iff`, `closure_minimal`, `dist_self`, `isClosed_closure`, `isPreconnected_closed_iff`, `subset_closure`

The proof also uses 296 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
