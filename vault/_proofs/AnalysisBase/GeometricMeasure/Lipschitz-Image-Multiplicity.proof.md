---
note: "Lipschitz-Image-Multiplicity"
lean_digest: "sha256:ee14e4d45d719d3ce3ea8b6b25a8b02ae976bb7568406ca5ce2f835a52261562"
---

<!-- generated:start -->
# Proof of The image and the multiplicity function of a Lipschitz map

The record of the Lean proof of [[Lipschitz-Image-Multiplicity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.nullMeasurableSet_image_of_lipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzMultiplicity`
- `AnalysisBase.GeometricMeasure.isCaratheodory_image_of_lipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzMultiplicity`
- `AnalysisBase.GeometricMeasure.aemeasurable_euclideanHausdorffMeasure_zero_inter_preimage_singleton_of_lipschitz`, in `AnalysisBase.GeometricMeasure.LipschitzMultiplicity`
- `AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_zero_inter_preimage_singleton_le`, in `AnalysisBase.GeometricMeasure.LipschitzMultiplicity`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Hausdorff-Measure-Zero-Is-Counting]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Int.abs_sub_lt_one_of_floor_eq_floor`, `Int.floor_div_natCast`, `Order.add_one_le_of_lt`, `Set.indicator_apply`, `abs_mul`, `abs_of_pos`, `abs_pos`, `bot_eq_zero'`, `exists_nat_ge`, `exists_pow_lt_of_lt_one`, `mul_lt_mul_of_pos_left`, `mul_pow`, `mul_sub`, `one_mul`, `one_pow`, `pow_le_pow_of_le_one`, `pow_pos`, `sub_ne_zero`
- Mathlib.Analysis (2): `PiLp.ext`, `dist_zero_right`
- Mathlib.Basic (8): `ENNReal.inv_ne_zero`, `ENNReal.natCast_ne_top`, `ENat.toENNReal_le`, `ENat.toENNReal_strictMono`, `ENat.toENNReal_zero`, `Set.Finite.prod`, `Set.not_finite`, `if_congr`
- Mathlib.Data (25): `ENat.natCast_lt_top`, `ENat.ne_top_iff_exists`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.encard_eq_coe_toFinset_card`, `Set.Infinite.encard_eq`, `Set.InjOn.encard_image`, `Set.disjoint_left`, `Set.encard_image_le`, `Set.encard_le_encard`, `Set.encard_lt_top_iff`, `Set.exists_subset_encard_eq`, `Set.ext`, `Set.iUnion_subset`, `Set.image_congr`, `Set.image_iUnion`, `Set.image_image`, `Set.image_mono`, `Set.image_union`, `Set.inter_iUnion`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.inter_univ`, `Set.subset_iUnion`
- Mathlib.Geometry (2): `EuclideanSpace.euclideanHausdorffMeasure_eq_volume`, `MeasureTheory.Measure.euclideanHausdorffMeasure_zero`
- Mathlib.MeasureTheory (37): `AEMeasurable.iSup`, `AEMeasurable.indicator₀`, `AEMeasurable.tsum`, `Continuous.measurable`, `Disjoint.aedisjoint`, `Int.measurable_floor`, `IsClosed.measurableSet`, `Measurable.comp`, `Measurable.mul`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_sdiff_lt`, `MeasurableSet.iUnion`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.union`, `MeasureTheory.Measure.count_apply_finite`, `MeasureTheory.Measure.count_apply_infinite`, `MeasureTheory.NullMeasurableSet.exists_measurable_subset_ae_eq`, `MeasureTheory.NullMeasurableSet.inter`, `MeasureTheory.NullMeasurableSet.of_null`, `MeasureTheory.NullMeasurableSet.union`, `MeasureTheory.OuterMeasure.isCaratheodory_of_measure_eq_zero`, `MeasureTheory.ae_eq_set`, `MeasureTheory.ae_of_all`, `MeasureTheory.le_toOuterMeasure_caratheodory`, `MeasureTheory.lintegral_iSup'`, `MeasureTheory.lintegral_indicator_const₀`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_iUnion_null`, `MeasureTheory.measure_iUnion₀`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_null`, `aemeasurable_const`, `measurable_const`, `measurable_pi_iff`
- Mathlib.Order (24): `Disjoint.mono`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.eventually_all_finite`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `Set.mem_iUnion`, `Set.sdiff_subset_sdiff_right`, `Set.union_sdiff_cancel`, `StrictMono.monotone`, `bot_le`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_refl`, `le_top`, `lt_of_le_of_lt`, `monotone_nat_of_le_succ`, `sdiff_sdiff_right_self`
- Mathlib.Topology (15): `Continuous.continuousAt`, `ENNReal.tendsto_inv_nat_nhds_zero`, `ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `ENNReal.tsum_set_one`, `ENat.continuous_toENNReal`, `IsCompact.image`, `IsCompact.isClosed`, `LipschitzWith.continuous`, `LipschitzWith.lipschitzOnWith`, `Metric.isClosed_closedBall`, `Monotone.map_iSup_of_continuousAt`, `ge_of_tendsto'`, `tsum_congr`, `tsum_subtype`
- TauCeti.MeasureTheory (1): `LipschitzOnWith.euclideanHausdorffMeasure_image_le`

The proof also uses 425 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
