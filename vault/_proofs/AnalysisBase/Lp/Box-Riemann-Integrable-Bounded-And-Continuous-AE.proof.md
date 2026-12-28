---
note: "Box-Riemann-Integrable-Bounded-And-Continuous-AE"
lean_digest: "sha256:b540f4c8b7c9aafbe82fe6a4cf96c2b6de2b6717f79bb3d4908c88a060c966ec"
---

<!-- generated:start -->
# Proof of A Riemann-integrable function on a box is bounded and almost everywhere continuous

The record of the Lean proof of [[Box-Riemann-Integrable-Bounded-And-Continuous-AE]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.isBounded_image_Icc_of_boxIntegrable_riemann`, in `AnalysisBase.Lp.RiemannLebesgue`
- `AnalysisBase.Lp.continuousWithinAt_ae_of_boxIntegrable_riemann`, in `AnalysisBase.Lp.RiemannLebesgue`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Finset.prod_pos`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sdiff`, `Finset.sum_sub_distrib`, `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `abs_sub_comm`, `add_le_add`, `add_nonneg`, `div_nonneg`, `div_one`, `div_pos`, `exists_nat_one_div_lt`, `half_pos`, `le_abs_self`, `le_div_iff₀`, `le_div_iff₀'`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `mul_sub`, `nonpos_iff_eq_zero`, `one_mul`, `one_ne_zero`, `smul_sub`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `two_mul`, `zero_add`, `zero_le_two`, `zero_lt_one`
- Mathlib.Analysis (26): `BoxIntegral.Box.Icc_eq_pi`, `BoxIntegral.Box.Ioo_ae_eq_Icc`, `BoxIntegral.Box.Ioo_subset_Icc`, `BoxIntegral.Box.coe_ae_eq_Icc`, `BoxIntegral.Box.coe_eq_pi`, `BoxIntegral.Box.isBounded_Icc`, `BoxIntegral.Box.le_iff_Icc`, `BoxIntegral.Box.lower_ne_upper`, `BoxIntegral.Box.measurableSet_Icc`, `BoxIntegral.Box.measure_coe_lt_top`, `BoxIntegral.Box.upper_mem_Icc`, `BoxIntegral.Box.volume_apply'`, `BoxIntegral.Integrable.convergenceR_cond`, `BoxIntegral.Integrable.dist_integralSum_integral_le_of_memBaseSet`, `BoxIntegral.IntegrationParams.exists_memBaseSet_isPartition`, `BoxIntegral.Prepartition.IsPartition.iUnion_eq`, `BoxIntegral.Prepartition.le_of_mem`, `BoxIntegral.Prepartition.mem_iUnion`, `BoxIntegral.TaggedPrepartition.IsSubordinate.diam_le`, `OscillationWithin.eq_zero_iff_continuousWithinAt`, `Real.norm_of_nonneg`, `dist_eq_norm`, `isBounded_iff_forall_norm_le`, `norm_add_le`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (12): `ENNReal.le_of_forall_pos_le_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `eq_or_ne`
- Mathlib.Data (12): `Finset.filter_subset`, `Finset.mem_filter`, `Finset.mem_sdiff`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.iUnion₂_congr`, `Set.mem_biUnion`, `Set.mem_iUnion₂`, `Set.pi_congr`
- Mathlib.MeasureTheory (8): `MeasureTheory.Measure.restrict_apply'`, `MeasureTheory.ae_eq_set`, `MeasureTheory.ae_iff`, `MeasureTheory.measure_biUnion_finset_le`, `MeasureTheory.measure_iUnion_null`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_le`
- Mathlib.Order (17): `Filter.EventuallyEqSet.symm`, `Filter.EventuallyEqSet.trans`, `Filter.image_mem_map`, `Filter.mem_of_superset`, `LE.le.not_gt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `Set.mem_Ioi`, `Set.mem_iUnion`, `biInf_le`, `le_of_eq`, `le_of_not_gt`, `le_rfl`, `le_total`, `ne_of_gt`
- Mathlib.Topology (13): `Finset.closure_biUnion`, `IsOpen.mem_nhds`, `Metric.dist_le_diam_of_mem`, `Metric.ediam_image_le_iff`, `Metric.mem_closedBall`, `Real.dist_eq`, `closure_Ioc`, `closure_pi_set`, `dist_triangle_right`, `edist_dist`, `isOpen_Ioo`, `isOpen_set_pi`, `nhdsWithin_le_nhds`

The proof also uses 376 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
