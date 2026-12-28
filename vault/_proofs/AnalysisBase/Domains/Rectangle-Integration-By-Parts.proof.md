---
note: "Rectangle-Integration-By-Parts"
lean_digest: "sha256:512e5d1b0bf5f433f334afc5a3c5c98f63542c4c9c4148a1beb690782bf28d2f"
---

<!-- generated:start -->
# Proof of Integration by parts on a closed rectangle

The record of the Lean proof of [[Rectangle-Integration-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_ibp_weak_fst`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_weak_snd`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_fst`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_snd`, in `AnalysisBase.Domains.RectangleParts`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_comm`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (3): `ContDiffOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `enorm_ne_top`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.prod_mono`
- Mathlib.MeasureTheory (24): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `IsOpen.measurableSet`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.Integrable.prod_right_ae`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`, `intervalIntegral.integral_of_le`
- Mathlib.Order (8): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `le_rfl`, `max_eq_right`, `min_eq_left`
- Mathlib.Topology (11): `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `IsCompact.prod`, `IsOpen.prod`, `continuous_const`, `continuous_id`, `isOpen_Ioo`

The proof also uses 212 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
