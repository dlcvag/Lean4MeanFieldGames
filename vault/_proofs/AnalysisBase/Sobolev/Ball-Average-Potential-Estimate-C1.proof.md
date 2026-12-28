---
note: "Ball-Average-Potential-Estimate-C1"
lean_digest: "sha256:e05075eb0f8d0942e34f9b6063e866eb468332bb3585de565d84fdaf67ee1650"
---

<!-- generated:start -->
# Proof of Ball-average potential estimate for $C^1$ functions

The record of the Lean proof of [[Ball-Average-Potential-Estimate-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.ball_average_potential_estimate_c1`, in `AnalysisBase.Sobolev.MorreyC1`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Ball-Potential-Estimate-C1]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `CharP.cast_eq_zero`, `abs_zero`, `div_one`, `div_pos`, `inv_pos_of_pos`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_pos`, `smul_eq_mul`, `sub_self`, `sub_zero`
- Mathlib.Analysis (6): `ContinuousLinearMap.opNorm_subsingleton`, `Real.rpow_natCast`, `Real.rpow_one`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `norm_zero`
- Mathlib.Basic (3): `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Set.univ_inter`
- Mathlib.LinearAlgebra (1): `Module.nontrivial_of_finrank_pos`
- Mathlib.MeasureTheory (14): `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Measure.addHaar_ball_of_pos`, `MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ae_eq_of_subset_of_measure_ge`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero'`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setIntegral_congr_set`, `Metric.measure_ball_pos`, `measurableSet_ball`
- Mathlib.Order (6): `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_of_lt`, `le_refl`, `ne_of_gt`
- Mathlib.Topology (2): `Metric.ball_subset_closedBall`, `Metric.mem_closedBall_self`

The proof also uses 235 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
