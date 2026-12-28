---
note: "Ehrling-Lemma-Compact-Operator"
lean_digest: "sha256:f3e7ca5167b168cdbbebe3410733788e1bd179773f36a0ef0a10ae7b2a434d10"
---

<!-- generated:start -->
# Proof of Ehrling's lemma for a compact operator

The record of the Lean proof of [[Ehrling-Lemma-Compact-Operator]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_norm_le_eps_mul_add_of_isCompactOperator`, in `AnalysisBase.Sobolev.LipschitzMorreyCompact`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Right.add_pos_of_nonneg_of_pos`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_one`, `inv_mul_cancel₀`, `inv_pos`, `le_div_iff₀`, `map_zero`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_one_div`, `mul_pos`, `one_div`, `one_mul`, `one_ne_zero`, `sub_nonneg`
- Mathlib.Analysis (12): `ContinuousLinearMap.le_opNorm`, `Filter.Tendsto.norm`, `IsCompactOperator.image_subset_compact_of_bounded`, `isBounded_iff_forall_norm_le`, `norm_inv`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (8): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LT.lt.ne'`, `StrictMono.id_le`, `le_of_lt`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (6): `Continuous.tendsto`, `Filter.Tendsto.const_mul`, `IsCompact.tendsto_subseq`, `ge_of_tendsto`, `squeeze_zero`, `tendsto_nhds_unique`

The proof also uses 259 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
