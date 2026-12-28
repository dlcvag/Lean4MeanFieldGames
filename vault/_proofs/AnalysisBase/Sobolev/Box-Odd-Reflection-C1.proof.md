---
note: "Box-Odd-Reflection-C1"
lean_digest: "sha256:aad0f69c869a05f0efa49589e5d44809fa4a1e9d60ebc5f9a99e64c6c9d7244b"
---

<!-- generated:start -->
# Proof of C¹ odd reflection across a box face

The record of the Lean proof of [[Box-Odd-Reflection-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_odd_reflection_c1`, in `AnalysisBase.Sobolev.BoxReflection`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Finset.sum_congr`, `Finset.univ_sum_single`, `Pi.add_apply`, `Pi.single_congr`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_apply`, `add_nonneg`, `add_zero`, `ite_mul`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `map_sum`, `mul_one`, `neg_apply`, `neg_mul`, `neg_neg`, `neg_zero`, `one_mul`, `one_smul`, `pow_one`, `smul_apply`, `smul_eq_mul`, `zero_smul`
- Mathlib.Analysis (37): `Asymptotics.IsBigO.of_bound`, `Asymptotics.IsBigO.trans_isLittleO`, `Asymptotics.IsLittleO.add`, `Asymptotics.IsLittleO.norm_left`, `Asymptotics.isLittleO_norm_left`, `ContDiff.add`, `ContDiff.contDiffAt`, `ContDiffAt.comp`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.contDiffWithinAt`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.neg`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.smul_const`, `HasDerivAt.unique`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_of_eventuallyEq`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `Real.norm_of_nonneg`, `contDiffAt_one_iff`, `contDiff_const`, `hasDerivAt_const`, `hasDerivAt_const_add_iff`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_iff_isLittleO`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.mem_preimage`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (3): `Function.update_congr`, `Function.update_of_ne`, `Function.update_self`
- Mathlib.Order (16): `Filter.Eventually.of_forall`, `Filter.inter_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `Pi.le_def`, `Set.mem_Icc`, `Set.pi_univ_Icc`, `ge_of_eq`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trichotomy`, `ne_of_lt`, `not_lt_of_gt`
- Mathlib.Topology (19): `ContinuousAt.congr_of_eventuallyEq`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.eq_1`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.single_apply`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `Ioo_mem_nhds`, `IsOpen.mem_nhds`, `continuous_apply`, `continuous_const`, `interior_Icc`, `interior_pi_set`, `interior_subset`, `isOpen_interior`, `isOpen_lt`, `mem_nhds_iff`, `squeeze_zero`

The proof also uses 300 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
