---
note: "Spacetime-Coupling-Pos-Of-StrictMono"
lean_digest: "sha256:023fe7ab6719782cae492ccfee9d584c50f32b78baa793140c8366cc2d132ab4"
---

<!-- generated:start -->
# Proof of Spacetime coupling positivity from strict local monotonicity

The record of the Lean proof of [[Spacetime-Coupling-Pos-Of-StrictMono]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.spacetime_coupling_pos_of_strictMono`, in `MFG.Uniqueness.TimeDependent`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Int.floor_le`, `Int.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_lt_one`, `div_pos`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_pos`, `sub_eq_zero`, `sub_neg`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_zero`
- Mathlib.Analysis (3): `PiLp.continuous_ofLp`, `PiLp.continuous_toLp`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (7): `Int.cast_neg`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_univ`, `Set.mem_univ`
- Mathlib.MeasureTheory (20): `Continuous.locallyIntegrable`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `MeasurableEquiv.measurable`, `MeasurableSet.preimage`, `MeasurableSet.prod`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_prod`, `MeasureTheory.measure_mono_null`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.tendsto_add_atTop_nat`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_trichotomy`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `Filter.Tendsto.add`, `Filter.Tendsto.mul`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.inter`, `IsOpen.preimage`, `IsOpen.prod`, `continuous_const`, `continuous_fst`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_lt`, `isOpen_set_pi`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_pi_nhds`

The proof also uses 339 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
