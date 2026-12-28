---
note: "ABGU-Theorem-Example-Stationary"
lean_digest: "sha256:2d6fc03f6cfee251335615bb8d55e3d60b12e71a49b5e063e91f4842e17a231e"
---

<!-- generated:start -->
# Proof of The stationary example (Example 2.5)

The record of the Lean proof of [[ABGU-Theorem-Example-Stationary]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `RankingMFPChallenge.Theorems.example_stationary`, in `Papers.AlmadehBakaryanGomesUcer2026.Example`

## Prerequisites

### Used in the statement

- [[ABGU-Boundary-Data]]
- [[ABGU-Lagrangian]]
- [[ABGU-Rectangle]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Perspective-Function]]
- [[ABGU-Reference-Potential]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Hamiltonian-Assumption]]
- [[ABGU-Stationary-Example-Data]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `abs_nonneg`, `add_div`, `div_le_div_of_nonneg_right`, `div_le_self`, `div_one`, `mul_one`, `neg_abs_le`, `neg_div`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `smul_apply`, `sq_abs`, `sq_nonneg`, `sub_eq_add_neg`, `zero_div`, `zero_lt_one`
- Mathlib.Analysis (33): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.div_const`, `ContDiff.fst`, `ContDiff.mul`, `ContDiff.pow`, `ContDiff.snd`, `ContDiff.sub`, `HasDerivAt.add_const`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.div_const`, `HasDerivAt.fun_mul`, `HasDerivAt.fun_sub`, `HasDerivAt.mul`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivWithinAt.fderivWithin`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `contDiff_const`, `contDiff_id`, `contDiff_snd`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_id'`, `hasDerivAt_pow`, `hasFDerivAt_snd`, `tendsto_norm_cocompact_atTop`, `uniqueDiffOn_Icc`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (2): `Continuous.intervalIntegrable`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`
- Mathlib.Order (16): `Filter.Tendsto.atTop_div_const`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop_mono'`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `ciSup_le`, `le_antisymm`, `le_ciSup`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (9): `Continuous.const_mul`, `Continuous.fun_sub`, `Filter.Tendsto.atTop_add`, `IsOpen.mem_nhds`, `cocompact_eq_atBot_atTop`, `continuous_const`, `continuous_id'`, `isOpen_Ioo`, `tendsto_const_nhds`

The proof also uses 365 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
