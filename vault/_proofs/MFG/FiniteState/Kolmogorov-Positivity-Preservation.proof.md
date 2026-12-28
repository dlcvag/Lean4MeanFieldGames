---
note: "Kolmogorov-Positivity-Preservation"
lean_digest: "sha256:b97b01e9a3ea38771c46e708ec55f65e348d5e6963df59da0c70bb6b6d0a8505"
---

<!-- generated:start -->
# Proof of Positivity preservation for the finite-state Kolmogorov equation

The record of the Lean proof of [[Kolmogorov-Positivity-Preservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.FiniteState.kolmogorov_nonneg`, in `MFG.FiniteState.Kolmogorov`

## Prerequisites

### Used in the statement

- [[Finite-State-Kolmogorov-Solution]]
- [[Markov-Transition-Rate-Matrix]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Finset.mul_sum`, `Finset.sum_add_sum_compl`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_ite`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_nonpos`, `add_pos_of_nonneg_of_pos`, `add_zero`, `div_eq_inv_mul`, `div_one`, `div_pos`, `div_pos_iff_of_pos_right`, `inv_nonneg`, `mul_min_of_nonneg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_div`, `neg_eq_zero`, `neg_neg`, `neg_nonneg`, `neg_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_zero`, `two_pos`
- Mathlib.Analysis (10): `HasDerivWithinAt.congr_of_eventuallyEq`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.fun_add`, `HasDerivWithinAt.fun_sum`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `hasDerivWithinAt_iff_tendsto_slope`
- Mathlib.Data (6): `Finset.filter_univ_mem`, `Finset.mem_compl`, `Finset.mem_filter`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (35): `BddAbove.mono`, `Eq.le`, `Filter.Eventually.and`, `Filter.NeBot.nonempty_of_mem`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_subset_Icc_right`, `Set.notMem_Ioi`, `Set.sdiff_singleton_eq_self`, `bddAbove_Icc`, `eq_or_lt_of_le`, `le_antisymm`, `le_csSup`, `le_of_not_gt`, `le_rfl`, `lt_irrefl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_trichotomy`, `min_eq_left`, `min_eq_right`, `min_eq_right_iff`, `min_le_right`, `min_self`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (19): `Continuous.continuousAt`, `Continuous.min`, `ContinuousAt.tendsto`, `ContinuousOn.inf`, `ContinuousOn.mul`, `ContinuousWithinAt.mono`, `Ioo_mem_nhdsGT`, `IsClosed.csSup_mem`, `IsClosed.isClosed_le`, `continuousOn_const`, `continuousOn_finsetSum`, `continuousOn_id`, `continuous_const`, `continuous_id`, `gt_mem_nhds`, `isClosed_Icc`, `lt_mem_nhds`, `nhdsWithin_Ioi_neBot`, `self_mem_nhdsWithin`

The proof also uses 336 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
