---
note: "Fundamental-Theorem-Affine-Geometry"
lean_digest: "sha256:baf70a1c635644240a485cb29c1df26664509a1932abec0c583318aea0618b3c"
---

<!-- generated:start -->
# Proof of Fundamental theorem of affine geometry

The record of the Lean proof of [[Fundamental-Theorem-Affine-Geometry]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_isUnit_matrix_of_injective_image_line`, in `AnalysisBase.Convex.AffineCollineation`
- `AnalysisBase.Convex.exists_affineEquiv_euclidean_of_injective_image_line`, in `AnalysisBase.Convex.AffineCollineation`
- `AnalysisBase.Convex.exists_affineEquiv_of_injective_image_line`, in `AnalysisBase.Convex.AffineCollineation`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `LinearEquiv.symm_trans_self`, `LinearMap.comp.congr_simp`, `LinearMap.ext_ring`, `Real.ringHom_apply`, `Submodule.add_mem`, `Submodule.add_mem_sup`, `Submodule.ext`, `Submodule.mem_sup_left`, `Submodule.mem_sup_right`, `Submodule.smul_mem`, `Submodule.sub_mem`, `Submodule.zero_mem`, `add_comm`, `add_right_cancel`, `add_smul`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_one`, `eq_neg_of_add_eq_zero_right`, `eq_sub_of_add_eq`, `inv_mul_cancel₀`, `isUnit_iff_exists_inv`, `mul_inv_cancel₀`, `mul_one`, `neg_eq_zero`, `neg_one_smul`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_add`, `smul_eq_zero`, `smul_neg`, `smul_smul`, `smul_sub`, `smul_zero`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_left_inj`, `sub_ne_zero`, `sub_self`, `sub_smul`, `zero_add`, `zero_smul`
- Mathlib.Analysis (1): `finrank_euclideanSpace`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (8): `Finset.card_singleton`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_singleton`, `Set.singleton_subset_iff`, `Set.toFinset_singleton`
- Mathlib.LinearAlgebra (19): `AffineEquiv.map_vadd`, `AffineMap.lineMap_apply_module`, `LinearMap.injective_iff_surjective`, `LinearMap.pi_ext'`, `LinearMap.toMatrix'_comp`, `LinearMap.toMatrix'_id`, `LinearMap.toMatrix'_mulVec`, `Matrix.det_mul`, `Matrix.det_one`, `Submodule.mem_span_singleton`, `Submodule.mem_sup`, `Submodule.span_le`, `Submodule.subset_span`, `affineSpan_pair_eq_of_mem_of_mem_of_ne`, `finrank_span_le_card`, `finrank_top`, `left_mem_affineSpan_pair`, `mem_affineSpan_pair_iff_exists_lineMap_eq`, `right_mem_affineSpan_pair`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (1): `lt_irrefl`
- Mathlib.Topology (1): `ContinuousLinearEquiv.symm_apply_apply`

The proof also uses 376 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
