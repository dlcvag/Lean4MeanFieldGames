---
note: "Compact-Operator-Spectrum"
lean_digest: "sha256:02dde31409aa3737611929919be4f59205b1adb7987843c6f3f9d7282213f886"
---

<!-- generated:start -->
# Proof of Spectrum of a Compact Operator on an Infinite-Dimensional Banach Space

The record of the Lean proof of [[Compact-Operator-Spectrum]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum`, in `AnalysisBase.FunctionalAnalysis.CompactOperators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `IsUnit.neg_iff`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.add_mem`, `Submodule.mem_comap`, `Submodule.smul_mem`, `Submodule.sub_mem`, `Submodule.subtype_apply`, `Submodule.zero_mem`, `Units.val_mul`, `exists_nat_gt`, `inv_anti₀`, `inv_le_comm₀`, `inv_pos_of_pos`, `inv_smul_smul₀`, `map_add`, `map_zero`, `mul_inv_cancel`, `mul_one`, `neg_neg_of_pos`, `neg_zero`, `one_apply_eq_self`, `smul_add`, `smul_sub`, `smul_zero`, `spectrum.mem_iff`, `sub_self`, `zero_add`, `zero_sub`
- Mathlib.Analysis (12): `FiniteDimensional.of_isCompactOperator_id`, `IsCompactOperator.comp_clm`, `IsCompactOperator.hasEigenvalue_iff_mem_spectrum`, `IsCompactOperator.image_closedBall_subset_compact`, `dist_eq_norm`, `dist_zero_right`, `mem_closedBall_zero_iff`, `norm_inv`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `riesz_lemma_of_lt_one`
- Mathlib.Basic (3): `Countable.exists_injective_nat`, `Set.Infinite.to_subtype`, `Set.not_finite`
- Mathlib.Data (17): `Function.Injective.injOn`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.Finite.bddAbove`, `Set.Finite.countable`, `Set.Finite.image`, `Set.Finite.preimage`, `Set.Finite.subset`, `Set.countable_iUnion`, `Set.ext`, `Set.image_mono`, `Set.mem_range`, `Set.mem_sdiff`, `Set.mem_singleton_iff`, `Subtype.val_injective`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (8): `FiniteDimensional.span_of_finite`, `LinearIndependent.notMem_span_image`, `Module.End.HasEigenvalue.exists_hasEigenvector`, `Module.End.HasEigenvector.apply_eq_smul`, `Module.End.eigenvectors_linearIndependent'`, `Submodule.span_induction`, `Submodule.span_mono`, `Submodule.subset_span`
- Mathlib.Logic (3): `Equiv.apply_symm_apply`, `Equiv.injective`, `Function.Embedding.injective`
- Mathlib.Order (7): `Set.Iic_subset_Iic`, `Set.finite_Iic`, `Set.mem_Iic`, `Set.mem_iUnion`, `eq_or_lt_of_le`, `le_of_not_gt`, `le_rfl`
- Mathlib.SetTheory (1): `Function.Embedding.antisymm`
- Mathlib.Topology (5): `Filter.Tendsto.cauchySeq`, `IsCompact.tendsto_subseq`, `Metric.cauchySeq_iff'`, `Metric.tendsto_atTop`, `Submodule.closed_of_finiteDimensional`

The proof also uses 375 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
