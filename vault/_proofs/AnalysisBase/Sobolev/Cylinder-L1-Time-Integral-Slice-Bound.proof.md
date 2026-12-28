---
note: "Cylinder-L1-Time-Integral-Slice-Bound"
lean_digest: "sha256:0359d23c71ee51940f2d21d2c7ae40c5d93d95099b4c2e7e254a1ed7b789926d"
---

<!-- generated:start -->
# Proof of L1 bound for time integrals of integrable cylinder functions

The record of the Lean proof of [[Cylinder-L1-Time-Integral-Slice-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_one_intervalSlice_le`, in `AnalysisBase.Sobolev.CylinderRepresentative`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `abs_neg`, `abs_of_nonneg`
- Mathlib.Analysis (2): `enorm_neg`, `norm_nonneg`
- Mathlib.Data (1): `Set.inter_eq_left`
- Mathlib.MeasureTheory (26): `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.neg`, `MeasureTheory.AEStronglyMeasurable.prod_swap`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_prod_eq_prod_univ`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_nonneg`, `Real.volume_uIoc`, `intervalIntegral.integral_of_ge`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`, `measurableSet_uIoc`
- Mathlib.Order (8): `LE.le.trans`, `Set.Icc_subset_Icc`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `le_min`, `le_total`, `max_le`

The proof also uses 137 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
