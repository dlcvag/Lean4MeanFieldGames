---
note: "Coupling-Primitive"
lean_digest: "sha256:3a8318063087788b20d056b890414e10b144362e07ed1f229c9b5ffedbb89d2d"
---

<!-- generated:start -->
# Proof of Growth and strict convexity of a coupling primitive

The record of the Lean proof of [[Coupling-Primitive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.coupling_primitive`, in `AnalysisBase.Convex.CouplingPrimitive`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Coupling-Endpoint]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_pos'`, `div_eq_mul_inv`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `inv_anti₀`, `inv_nonneg`, `mul_add`, `mul_comm`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `pow_pos`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_zero`, `zero_lt_one`
- Mathlib.Analysis (15): `HasDerivAt.deriv`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.hasDerivAt`, `Real.norm_eq_abs`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.self_le_rpow_of_one_le`, `Real.young_inequality_of_nonneg`, `Real.zero_rpow`, `StrictMonoOn.strictConvexOn_of_deriv`, `convex_Ici`, `enorm_ne_top`, `integral_rpow`, `intervalIntegral.intervalIntegrable_rpow'`
- Mathlib.Basic (1): `Real.HolderConjugate.conjExponent`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (16): `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.add`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_const`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on_of_le_Ioo`, `intervalIntegral.integral_sub`, `measurableSet_Ioo`, `measure_Ioo_lt_top`
- Mathlib.Order (11): `Filter.Eventually.mono`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `StrictMonoOn.monotoneOn`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (3): `ContinuousOn.mono`, `Ici_mem_nhds`, `interior_Ici`

The proof also uses 350 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
