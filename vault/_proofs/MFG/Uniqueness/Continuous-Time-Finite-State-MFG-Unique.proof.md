---
note: "Continuous-Time-Finite-State-MFG-Unique"
lean_digest: "sha256:77ae7882914541d44b8bbf2e30d20488f558518457dd3d30963fb20967d7815c"
---

<!-- generated:start -->
# Proof of Lasry–Lions uniqueness for continuous-time finite-state MFGs

The record of the Lean proof of [[Continuous-Time-Finite-State-MFG-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions`, in `MFG.Uniqueness.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Difference-Vector]]
- [[Continuous-Time-Finite-State-MFG-Solution]]
- [[Finite-State-Lasry-Lions-Monotone-On]]
- [[Finite-State-Probability-Simplex]]
- [[Finite-State-Strictly-Lasry-Lions-Monotone-On]]
- [[Markov-Transition-Rate-Matrix]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_nonpos`, `Finset.sum_sub_distrib`, `div_nonpos_of_nonpos_of_nonneg`, `div_one`, `div_pos`, `mul_add`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_sub`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_le_sub_right`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_zero`, `two_pos`, `zero_sub`
- Mathlib.Analysis (16): `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.fun_mul`, `HasDerivWithinAt.fun_sub`, `HasDerivWithinAt.fun_sum`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `UniqueDiffWithinAt.eq_deriv`, `antitoneOn_of_hasDerivWithinAt_nonpos`, `convex_Icc`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `uniqueDiffOn_Icc`
- Mathlib.Data (7): `Finset.exists_mem_eq_sup'`, `Finset.le_sup'`, `Finset.mem_univ`, `Finset.sup'_le_iff`, `Finset.univ_nonempty`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (18): `Eq.ge`, `Eq.le`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `Set.notMem_Ioi`, `Set.sdiff_singleton_eq_self`, `eq_or_lt_of_le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (9): `ContinuousOn.finset_sup'_apply`, `ContinuousOn.mul`, `ContinuousOn.sub`, `Ioo_mem_nhdsGT`, `IsCompact.exists_isMaxOn`, `continuousOn_const`, `continuousOn_id`, `interior_subset`, `le_of_tendsto`

The proof also uses 338 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
