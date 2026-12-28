---
note: "Unitary-Spectrum-On-Circle"
lean_digest: "sha256:f58d4da330ca8fb6ec08b25f792ee3cd458ac3bc78a26bf7821d0bb8a818ee2f"
---

<!-- generated:start -->
# Proof of Spectrum of a surjective complex linear isometry lies on the unit circle

The record of the Lean proof of [[Unitary-Spectrum-On-Circle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.spectrum_subset_sphere_of_unitary`, in `AnalysisBase.FunctionalAnalysis.SpectrumBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Algebra.algebraMap_eq_smul_one`, `IsUnit.neg_iff`, `add_zero`, `injective_iff_map_eq_zero`, `inv_anti₀`, `inv_inv`, `inv_mul_eq_div`, `inv_nonneg`, `le_div_iff₀`, `mul_inv_cancel`, `mul_le_mul_of_nonneg_left`, `neg_zero`, `one_apply_eq_self`, `one_mul`, `smul_apply`, `spectrum.mem_iff`, `sub_apply`, `sub_smul`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (14): `ContinuousLinearMap.isUnit_iff_bijective`, `ContinuousLinearMap.norm_id_le`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_smul_le`, `Units.norm_pos`, `Units.val_add`, `mem_sphere_zero_iff_norm`, `norm_eq_zero`, `norm_nonneg`, `norm_smul`, `norm_sub_norm_le`, `norm_sub_rev`, `norm_zero`, `spectrum.norm_le_norm_of_mem`
- Mathlib.Basic (1): `subsingleton_or_nontrivial`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (5): `LE.le.lt_or_eq`, `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`, `lt_of_not_ge`

The proof also uses 259 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
