---
note: "Simplex-Extreme-Points"
lean_digest: "sha256:c0b843811ad284996cfd037d95daf02136376568265d333355f63d2e928ce26b"
---

<!-- generated:start -->
# Proof of Extreme Points of a Nondegenerate Simplex

The record of the Lean proof of [[Simplex-Extreme-Points]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.extremePoints_simplexHull`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Simplex-Hull]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Finset.add_sum_erase`, `Finset.sum_eq_zero`, `add_smul`, `add_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_zero`, `one_smul`, `pow_one`, `smul_eq_zero`, `smul_sub`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`
- Mathlib.Analysis (4): `AffineBasis.convexHull_eq_nonneg_coord`, `extremePoints_convexHull_subset`, `mem_extremePoints`, `subset_convexHull`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (6): `Finset.mem_univ`, `Finset.ne_of_mem_erase`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`
- Mathlib.LinearAlgebra (7): `AffineBasis.coord_apply_ne`, `AffineBasis.ext_elem`, `AffineBasis.sum_coord_apply_eq_one`, `AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one`, `AffineMap.apply_lineMap`, `AffineMap.lineMap_apply_module`, `Module.finrank_fintype_fun_eq_card`
- Mathlib.Order (1): `le_of_lt`

The proof also uses 237 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
