---
note: "HalfLine-Conjugate-Optimizer"
lean_digest: "sha256:aca29c6d549d598014c38d14f9bf1c31860a78036fa5a09e30351be83c9f38f8"
---

<!-- generated:start -->
# Proof of Half-line optimizer, threshold and active strict convexity

The record of the Lean proof of [[HalfLine-Conjugate-Optimizer]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.halfLine_conjugate_optimizer`, in `AnalysisBase.Convex.ConjugateOptimizer`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

- [[Subgradient-Field-Gradient]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Real.ringHom_apply`, `add_zero`, `conj_trivial`, `div_le_iff₀`, `div_one`, `inv_pos`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_apply`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (22): `ConcaveOn.sub_strictConvexOn`, `ConvexOn.le_slope_of_hasDerivWithinAt`, `ConvexOn.slope_le_of_hasDerivWithinAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.sub`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono`, `HasFDerivAt.hasDerivAt`, `IsLocalMax.hasDerivAt_eq_zero`, `Real.rpow_add_one`, `StrictConcaveOn.eq_of_isMaxOn`, `StrictConvexOn.convexOn`, `StrictMonoOn.strictConvexOn_of_deriv`, `convex_Ici`, `convex_Ioi`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope'`, `tendsto_rpow_atTop`
- Mathlib.Data (6): `EReal.coe_le_coe_iff`, `EReal.coe_sub`, `EReal.sub_top`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (25): `Filter.mp_mem`, `Filter.tendsto_atTop_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Ici_self`, `Set.Ioi_subset_Ici_self`, `Set.nonempty_Icc`, `Set.self_notMem_Ioi`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_not_ge`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `ne_of_gt`, `ne_of_lt`, `not_le`
- Mathlib.Topology (16): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Ici_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsMaxOn.isLocalMax`, `Monotone.continuous_of_surjective`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_subtype_val`, `ge_of_tendsto`, `interior_Ioi`, `self_mem_nhdsWithin`

The proof also uses 338 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
