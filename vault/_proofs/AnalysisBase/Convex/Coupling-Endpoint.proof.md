---
note: "Coupling-Endpoint"
lean_digest: "sha256:281b31041900ee8b7b4a460d4c7b3e1db569cb6469409e49b0754323ba27a068"
---

<!-- generated:start -->
# Proof of Right endpoint derivative of a coupling primitive

The record of the Lean proof of [[Coupling-Endpoint]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.coupling_endpoint`, in `AnalysisBase.Convex.CouplingPrimitive`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `abs_le`, `inv_nonneg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `zero_lt_one`
- Mathlib.Analysis (6): `HasDerivAt.hasDerivWithinAt`, `HasDerivWithinAt.congr_simp`, `Real.norm_eq_abs`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `enorm_ne_top`
- Mathlib.Data (3): `MonotoneOn.mono`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (13): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.stronglyMeasurableAtFilter`, `ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin`, `IntervalIntegrable.refl`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measure_Ioo_lt_top`
- Mathlib.Order (10): `Filter.Eventually.mono`, `Filter.Tendsto.mono_left`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.nonempty_Ioo`, `inf_le_left`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne`
- Mathlib.Topology (5): `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `Ioi_mem_nhds`, `MonotoneOn.tendsto_nhdsWithin_Ioo_right`, `isOpen_Ioi`

The proof also uses 242 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
