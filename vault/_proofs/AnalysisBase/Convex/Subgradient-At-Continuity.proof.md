---
note: "Subgradient-At-Continuity"
lean_digest: "sha256:4295b10808d7762c0a9a3f7ce92e216964f079364cf5d0f900bec5ee713829d0"
---

<!-- generated:start -->
# Proof of Subgradients at points of continuity

The record of the Lean proof of [[Subgradient-At-Continuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_subgradient_of_continuousAt`, in `AnalysisBase.Convex.Duality`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `abs_neg`, `abs_of_pos`, `add_div`, `add_le_add`, `add_zero`, `div_nonneg`, `div_pos`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `map_add`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_pos`, `zero_add`
- Mathlib.Analysis (3): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `geometric_hahn_banach_point_open`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (9): `Filter.Tendsto.eventually`, `Filter.inter_mem`, `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (13): `Continuous.continuousAt`, `Continuous.prodMk`, `Ici_mem_nhds`, `IsOpen.mem_nhds`, `Metric.mem_ball`, `Metric.mem_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `eventually_le_nhds`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `prod_mem_nhds`

The proof also uses 276 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
