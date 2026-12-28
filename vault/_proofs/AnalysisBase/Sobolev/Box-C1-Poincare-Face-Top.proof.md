---
note: "Box-C1-Poincare-Face-Top"
lean_digest: "sha256:ea077a4eab1651aac80deea50718f9a5a158cc2e319c57e7f46ec002e5982155"
---

<!-- generated:start -->
# Proof of L-infinity Poincaré inequality for $C^1$ functions vanishing on a box face

The record of the Lean proof of [[Box-C1-Poincare-Face-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_poincare_face_top`, in `AnalysisBase.Sobolev.BoxPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.prod_eq_zero`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_nonneg`, `abs_of_nonneg`, `abs_pos`, `abs_zero`, `mul_comm`, `mul_le_mul'`, `one_ne_zero`, `sub_ne_zero`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_le`
- Mathlib.Analysis (17): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousOn.enorm`, `ContinuousWithinAt.enorm`, `Convex.closure_interior_eq_closure_of_nonempty_interior`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.hasDerivWithinAt`, `HasFDerivAt.comp_hasDerivAt`, `convex_Icc`, `enorm_zero`, `hasDerivAt_const`, `hasDerivAt_id'`, `hasDerivAt_pi`, `ofReal_norm`
- Mathlib.Basic (9): `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `eq_or_ne`
- Mathlib.Data (11): `Fin.forall_iff_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.insertNth_self_removeNth`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_univ`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_univ`
- Mathlib.MeasureTheory (15): `ContinuousOn.aestronglyMeasurable`, `IsOpen.measurableSet`, `IsOpen.measure_eq_zero_iff`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.measure_mono_null`, `Real.volume_Icc_pi`, `measurableSet_Icc`
- Mathlib.Order (11): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Pi.le_def`, `Set.mem_Icc`, `le_of_not_gt`, `le_rfl`, `le_top`, `le_trans`, `lt_of_not_ge`, `not_le`
- Mathlib.Topology (15): `Continuous.comp_continuousOn`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.isOpen_inter_preimage`, `ContinuousOn.mono`, `ContinuousWithinAt.closure_le`, `ContinuousWithinAt.mono`, `IsClosed.closure_eq`, `continuousWithinAt_const`, `interior_maximal`, `interior_subset`, `isClosed_Icc`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_interior`, `isOpen_set_pi`

The proof also uses 317 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
