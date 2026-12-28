---
note: "Heat-Energy-Uniqueness-Torus"
lean_digest: "sha256:7c6666b7968267876dd2f939424dc48fbfdd5ae24ca961a3b6653069d66089f1"
---

<!-- generated:start -->
# Proof of Energy uniqueness for the heat equation on the unit torus

The record of the Lean proof of [[Heat-Energy-Uniqueness-Torus]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.EnergyUniquenessTorus.uniqueness`, in `PDEBase.Parabolic.EnergyUniquenessTorus`

## Prerequisites

### Used in the statement

- [[Heat-Classical-Solution-Interval]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Function.Periodic.eq`, `Function.Periodic.exists_mem_Ico₀`, `Function.Periodic.sub`, `neg_eq_zero`, `pow_one`, `pow_two`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (10): `ContinuousOn.norm`, `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.pow`, `HasDerivAt.sub`, `antitoneOn_of_deriv_nonpos`, `convex_Icc`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_image_of_mem`
- Mathlib.MeasureTheory (11): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `intervalIntegrable_const`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_zero`, `intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, `measurableSet_Ioc`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_antisymm`, `le_of_not_gt`, `le_refl`, `le_rfl`, `max_eq_right`, `min_eq_left`
- Mathlib.Topology (18): `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousOn.comp`, `ContinuousOn.const_mul`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `ContinuousOn.sub`, `Ioo_mem_nhds`, `IsCompact.bddAbove_image`, `IsCompact.prod`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `continuousOn_const`, `continuous_const`, `continuous_id`, `interior_Icc`, `self_mem_nhdsWithin`

The proof also uses 267 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
