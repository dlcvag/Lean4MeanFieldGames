---
note: "Heat-Backwards-Uniqueness-Torus"
lean_digest: "sha256:5b0b1124968924563b42c5c413c7dbf8a008b0bdfd1722593eea58a74a562c93"
---

<!-- generated:start -->
# Proof of Backwards uniqueness for the heat equation on the unit torus

The record of the Lean proof of [[Heat-Backwards-Uniqueness-Torus]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.EnergyUniquenessTorus.backwards_uniqueness`, in `PDEBase.Parabolic.EnergyUniquenessTorus`

## Prerequisites

### Used in the statement

- [[Heat-Classical-Solution-Interval]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Function.Periodic.eq`, `Function.Periodic.exists_mem_Ico₀`, `Function.Periodic.sub`, `inv_pow`, `mul_comm`, `mul_le_of_le_one_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_div`, `pow_le_one₀`, `pow_nonneg`, `pow_one`, `pow_pos`, `pow_succ`, `pow_two`, `pow_zero`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (15): `ContinuousOn.norm`, `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_sub`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul`, `HasDerivAt.pow`, `HasDerivAt.sub`, `antitoneOn_of_deriv_nonpos`, `convex_Icc`, `hasDerivAt_id`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.mem_image_of_mem`, `Set.prod_mono`
- Mathlib.MeasureTheory (13): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `intervalIntegrable_const`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, `measurableSet_Ioc`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `Set.Icc_subset_Icc_right`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_antisymm`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_not_ge`, `max_eq_right`, `min_eq_left`
- Mathlib.Topology (26): `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.comp`, `ContinuousOn.const_mul`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `ContinuousOn.sub`, `ContinuousWithinAt.tendsto`, `Filter.Tendsto.const_mul`, `Ioo_mem_nhds`, `IsCompact.bddAbove_image`, `IsCompact.prod`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `interior_Icc`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`

The proof also uses 336 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
