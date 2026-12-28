---
note: "Box-C1-Face-Trace-Inequality-Top"
lean_digest: "sha256:a02d090be00d346122a19df6f261bd6f67bfccb7deff26dc173dcb70e592f08d"
---

<!-- generated:start -->
# Proof of L-infinity coordinate-face trace inequality for C1 functions on a box

The record of the Lean proof of [[Box-C1-Face-Trace-Inequality-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_face_trace_le_top`, in `AnalysisBase.Sobolev.BoxTrace`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.prod_eq_zero`, `le_self_add`, `sub_nonpos`, `zero_le`
- Mathlib.Analysis (5): `ContDiffAt.continuousAt`, `ContinuousOn.enorm`, `ContinuousWithinAt.enorm`, `Convex.closure_interior_eq_closure_of_nonempty_interior`, `convex_Icc`
- Mathlib.Basic (1): `ENNReal.ofReal_eq_zero`
- Mathlib.Data (10): `Fin.forall_iff_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_univ`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_univ`
- Mathlib.MeasureTheory (15): `ContinuousOn.aestronglyMeasurable`, `IsOpen.measurableSet`, `IsOpen.measure_eq_zero_iff`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.measure_mono_null`, `Real.volume_Icc_pi`, `measurableSet_Icc`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.le`, `Pi.le_def`, `Set.mem_Icc`, `le_trans`, `lt_of_not_ge`, `not_le`
- Mathlib.Topology (19): `Continuous.continuousOn`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.comp`, `ContinuousOn.isOpen_inter_preimage`, `ContinuousOn.mono`, `ContinuousWithinAt.closure_le`, `ContinuousWithinAt.mono`, `IsClosed.closure_eq`, `continuousWithinAt_const`, `continuous_apply`, `continuous_const`, `continuous_pi_iff`, `interior_maximal`, `interior_subset`, `isClosed_Icc`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_interior`, `isOpen_set_pi`

The proof also uses 267 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
