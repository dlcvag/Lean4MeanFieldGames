---
note: "Directional-Derivative"
lean_digest: "sha256:b402812e6de4744ae69f6238713af1bcabff3e4db794dbff9a190820458ac540"
---

<!-- generated:start -->
# Proof of Directional derivatives of convex functions

The record of the Lean proof of [[Directional-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.directional_derivative_exists`, in `AnalysisBase.Convex.Subgradients`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `abs_div`, `abs_of_pos`, `add_sub_cancel`, `add_zero`, `div_le_iff₀`, `div_one`, `mul_comm`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_smul`, `smul_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_smul`
- Mathlib.Analysis (6): `ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior`, `ConvexOn.rightDeriv_le_slope_of_mem_interior`, `Real.norm_eq_abs`, `dist_eq_norm`, `hasDerivWithinAt_iff_tendsto_slope'`, `norm_smul`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.LinearAlgebra (2): `slope_def_field`, `slope_fun_def_field`
- Mathlib.Order (12): `Filter.Eventually.filter_mono`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `eq_or_lt_of_le`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (24): `ContinuousAt.const_add`, `ContinuousAt.eventually_mem`, `ContinuousAt.fun_smul`, `ContinuousAt.preimage_mem_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.dist`, `Filter.Tendsto.mul`, `LipschitzOnWith.dist_le_mul`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_mem_nhds`, `Real.dist_eq`, `continuousAt_const`, `continuousAt_id'`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `mem_interior_iff_mem_nhds`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`

The proof also uses 322 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
