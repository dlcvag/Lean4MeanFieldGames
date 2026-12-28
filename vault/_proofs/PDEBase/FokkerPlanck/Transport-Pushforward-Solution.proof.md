---
note: "Transport-Pushforward-Solution"
lean_digest: "sha256:0d8bca295ec5d51eb9aeed36eafb199410b620b9569b90dd48016ae342025371"
---

<!-- generated:start -->
# Proof of The push-forward of a measure by a flow solves the transport equation

The record of the Lean proof of [[Transport-Pushforward-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.transport_pushforward_solution`, in `PDEBase.FokkerPlanck.TransportPushforward`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `abs_lt`, `add_zero`, `map_add`, `neg_eq_zero`, `neg_neg_of_pos`, `one_ne_zero`, `sub_eq_zero_of_eq`, `zero_add`, `zero_apply`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (23): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.clm_apply`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.ext`, `deriv_const`, `fderiv_const_apply`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasFDerivAt_const`, `hasFDerivAt_id`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.preimage_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (14): `Continuous.aemeasurable`, `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousOn.intervalIntegrable`, `MeasurableSet.univ`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_id`, `MeasureTheory.continuousOn_of_dominated`, `MeasureTheory.continuous_of_dominated`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_map`, `MeasureTheory.integral_zero`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `Set.left_mem_uIcc`, `Set.uIcc_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`
- Mathlib.Topology (14): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `IsCompact.isClosed`, `IsCompact.prod`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `isCompact_uIcc`

The proof also uses 268 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
