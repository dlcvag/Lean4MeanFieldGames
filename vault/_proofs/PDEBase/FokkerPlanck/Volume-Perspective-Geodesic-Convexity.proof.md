---
note: "Volume-Perspective-Geodesic-Convexity"
lean_digest: "sha256:c6708865febd5a85c4ac69603cf8b16a4b9a6a4094c1b294e6e5dd9ac78ab6bd"
---

<!-- generated:start -->
# Proof of Convexity of the perspective energy along linear interpolation of lifts

The record of the Lean proof of [[Volume-Perspective-Geodesic-Convexity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.volumePerspective_geodesic_convex`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Volume-Perspective-Second-Derivative]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `add_zero`, `mul_nonneg`, `mul_pos`, `one_div_pos`, `one_mul`, `one_ne_zero`, `sq_nonneg`, `sub_nonneg`, `sub_zero`, `zero_le_one`, `zpow_nonneg`
- Mathlib.Analysis (38): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffAt.differentiableAt`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.deriv_of_isOpen`, `ContDiffOn.div`, `ContDiffOn.mul`, `ContDiffOn.of_le`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `convexOn_of_deriv2_nonneg`, `convex_Icc`, `hasDerivAt_const`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (2): `intervalIntegral.integral_congr`, `intervalIntegral.integral_nonneg`
- Mathlib.Order (9): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `le_of_lt`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (8): `ContinuousAt.continuousWithinAt`, `IsOpen.mem_nhds`, `continuous_const`, `interior_Icc`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_lt`, `isOpen_univ`
- TauCeti.Analysis (1): `TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`

The proof also uses 255 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
