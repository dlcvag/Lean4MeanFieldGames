---
note: "AG-Relaxed-Energy-Lebesgue"
lean_digest: "sha256:007d5b2f9c54b4f694284012e0ada610371624797ee656bd2039f47cb183e775"
---

<!-- generated:start -->
# Proof of Lebesgue decomposition of the relaxed energy (Section 5.1)

The record of the Lean proof of [[AG-Relaxed-Energy-Lebesgue]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.energyB_lebesgue`, in `Papers.AshrafyanGomes2026.RelaxedLebesgue`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Variation]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-B]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]

### Used only in the proof

- [[Notation]]
- [[AG-TD2-Density]]
- [[AG-Class-A]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[AG-Energy-Reading]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Fin.sum_univ_two`, `add_apply`, `add_zero`, `mul_one`, `sq_abs`, `zero_add`
- Mathlib.Analysis (7): `EuclideanSpace.norm_sq_eq`, `PiLp.ext`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `Real.sqrt_sq`, `norm_nonneg`
- Mathlib.Data (3): `Matrix.cons_val_fin_one`, `Set.inter_subset_right`, `Set.univ_inter`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (19): `MeasurableSet.compl`, `MeasurableSet.inter`, `MeasurableSet.univ`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.smul_const`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_le`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.restrict_apply`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.ae_of_all`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.measure_add_measure_compl`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setLIntegral_measure_zero`, `MeasureTheory.withDensity_apply`
- Mathlib.Order (4): `Eq.le`, `LE.le.trans`, `bot_le`, `le_antisymm`

The proof also uses 163 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
