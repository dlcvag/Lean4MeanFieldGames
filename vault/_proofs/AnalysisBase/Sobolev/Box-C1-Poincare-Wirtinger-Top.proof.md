---
note: "Box-C1-Poincare-Wirtinger-Top"
lean_digest: "sha256:080917a6c5bc3c03e5a0ba4c8ccf23c97012ccf9ec17c4c632b46073707b4a22"
---

<!-- generated:start -->
# Proof of L-infinity Poincaré–Wirtinger inequality for $C^1$ functions on a box

The record of the Lean proof of [[Box-C1-Poincare-Wirtinger-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top`, in `AnalysisBase.Sobolev.BoxPoincareEndpoint`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Finset.mul_sum`, `Finset.prod_congr`, `Finset.prod_eq_zero`, `Finset.prod_ne_zero_iff`, `Finset.single_le_sum`, `Finset.sum_le_sum`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_le`, `abs_nonneg`, `abs_pos`, `abs_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_one`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_ne_zero`, `sub_nonpos`, `sub_pos`, `sub_self`, `zero_le`
- Mathlib.Analysis (18): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousOn.enorm`, `ContinuousWithinAt.enorm`, `Convex.closure_interior_eq_closure_of_nonempty_interior`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.hasDerivWithinAt`, `HasFDerivAt.comp_hasDerivAt`, `convex_Icc`, `edist_eq_enorm_sub`, `enorm_zero`, `hasDerivAt_const`, `hasDerivAt_id'`, `hasDerivAt_pi`, `ofReal_norm`
- Mathlib.Basic (13): `ENNReal.inv_mul_cancel`, `ENNReal.inv_ne_top`, `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.prod_ne_top`, `eq_or_ne`
- Mathlib.Data (14): `Fin.forall_iff_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.insertNth_removeNth`, `Fin.insertNth_self_removeNth`, `Fin.sum_univ_eq_sum_range`, `Finset.mem_univ`, `Finset.univ_eq_empty`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_univ`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_univ`
- Mathlib.Logic (3): `Function.update_congr`, `Function.update_of_ne`, `Function.update_self`
- Mathlib.MeasureTheory (29): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `IsOpen.measurableSet`, `IsOpen.measure_eq_zero_iff`, `MeasureTheory.Integrable.smul_measure`, `MeasureTheory.Measure.ae_smul_measure_le`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.eLpNorm_zero`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_sub`, `MeasureTheory.measure_mono_null`, `MeasureTheory.norm_integral_le_of_norm_le_const`, `MeasureTheory.probReal_univ`, `MeasureTheory.setAverage_const`, `MeasureTheory.setAverage_eq'`, `Real.volume_Icc_pi`, `measurableSet_Icc`
- Mathlib.Order (14): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Pi.le_def`, `Set.mem_Icc`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_of_not_ge`, `not_le`
- Mathlib.Topology (18): `Continuous.comp_continuousOn`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.isOpen_inter_preimage`, `ContinuousOn.mono`, `ContinuousOn.sub`, `ContinuousWithinAt.closure_le`, `ContinuousWithinAt.mono`, `IsClosed.closure_eq`, `continuousOn_const`, `continuousWithinAt_const`, `edist_le_range_sum_edist`, `interior_maximal`, `interior_subset`, `isClosed_Icc`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_interior`, `isOpen_set_pi`

The proof also uses 449 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
