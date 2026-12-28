---
note: "Lagrangian-Lower-Bound"
lean_digest: "sha256:db0cfec3cb240b024fd2c77f02dffb3bdbb616b039aad10ca639632b8449d160"
---

<!-- generated:start -->
# Proof of Lagrangian lower bound from Hamiltonian growth

The record of the Lean proof of [[Lagrangian-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Systems.lagrangian_lower_bound`, in `MFG.Systems.HamiltonianBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Has-Gradient-At]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `abs_of_pos`, `add_le_add`, `add_smul`, `div_eq_mul_inv`, `div_le_div_iff_of_pos_right`, `div_le_iff₀`, `div_one`, `div_pos`, `le_div_iff₀`, `lt_div_iff₀`, `mul_inv_rev`, `mul_le_mul_iff_right₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_pos`, `smul_smul`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`
- Mathlib.Analysis (15): `ConvexOn.slope_le_of_hasDerivAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `HasGradientAt.hasFDerivAt`, `Real.continuous_rpow_const`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.rpow_add`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.zero_rpow`, `convex_univ`, `hasDerivAt_id`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (12): `Filter.Eventually.exists`, `Filter.Eventually.filter_mono`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (5): `Continuous.continuousAt`, `ContinuousAt.tendsto`, `eventually_lt_nhds`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`

The proof also uses 356 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
