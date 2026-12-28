---
note: "Lp-Sequences-Separable"
lean_digest: "sha256:aee63fa6b9a9d084566f37987289274c56492b8ee81be76e259a8226defdbfd6"
---

<!-- generated:start -->
# Proof of Separability of the Sequence Spaces l^p, c_0, and c

The record of the Lean proof of [[Lp-Sequences-Separable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.separableSpace_lp_and_c0_and_c`, in `AnalysisBase.FunctionalAnalysis.SequenceDuals`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_pi_single`, `Finset.sum_sub_distrib`, `abs_of_nonneg`, `abs_sub_comm`, `add_sub_cancel`, `add_zero`, `half_lt_self`, `half_pos`, `mul_one`, `sub_self`
- Mathlib.Analysis (8): `lp.coeFn_sum`, `lp.hasSum_single`, `lp.isometry_single`, `lp.norm_le_of_forall_le`, `lp.single_sub`, `norm_nonneg`, `norm_zero`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (1): `Iff.not`
- Mathlib.Data (2): `Fin.sum_univ_eq_sum_range`, `Finset.mem_range`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LT.lt.le`, `Set.mem_iUnion`, `le_trans`, `lt_of_le_of_lt`, `not_lt`
- Mathlib.Topology (20): `Continuous.add`, `Continuous.comp`, `Continuous.smul`, `HasSum.tendsto_sum_nat`, `Isometry.continuous`, `Metric.tendsto_atTop`, `Real.dist_0_eq_abs`, `Real.dist_eq`, `TopologicalSpace.IsSeparable.closure`, `TopologicalSpace.IsSeparable.iUnion`, `TopologicalSpace.IsSeparable.mono`, `TopologicalSpace.IsSeparable.separableSpace`, `TopologicalSpace.isSeparable_range`, `TopologicalSpace.isSeparable_univ_iff`, `continuous_apply`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_snd`, `mem_closure_of_tendsto`

The proof also uses 186 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
