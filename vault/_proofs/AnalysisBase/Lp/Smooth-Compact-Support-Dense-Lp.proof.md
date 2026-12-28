---
note: "Smooth-Compact-Support-Dense-Lp"
lean_digest: "sha256:3fbb2270f25a0372a4f8d7f274fcae10a8110312010f4e64a6cba0e15ac036ae"
---

<!-- generated:start -->
# Proof of Density of $C_c^\infty(\Omega)$ in $L^p(\Omega)$

The record of the Lean proof of [[Smooth-Compact-Support-Dense-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.smooth_compact_support_dense_lp`, in `AnalysisBase.Lp.Mollification`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Convolution-Support-Subset]]
- [[Mollifier-Tendsto-Lp]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Right.add_pos_of_nonneg_of_pos`, `Set.add_subset_add`, `Set.add_subset_add_left`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.indicator_sdiff`, `Set.support_indicator_subset`, `add_comm`, `add_le_add`, `div_lt_div_iff₀`, `div_pos`, `half_lt_self`, `half_pos`, `mul_pos`, `neg_neg_of_pos`, `neg_sub`, `sub_add_sub_cancel`, `sub_zero`
- Mathlib.Analysis (5): `ContDiff.add`, `ContDiffBump.contDiff_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`
- Mathlib.Basic (5): `ENNReal.add_halves`, `ENNReal.coe_pos`, `ENNReal.half_pos`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_pos`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_subset_right`, `Set.union_subset`
- Mathlib.MeasureTheory (19): `IsClosed.measurableSet`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_isClosed_sdiff_lt`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.induction_dense`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_neg`, `MeasureTheory.eLpNorm_restrict_le`, `MeasureTheory.exists_eLpNorm_indicator_le`, `MeasureTheory.integrable_of_integral_eq_one`, `MeasureTheory.memLp_indicator_const`
- Mathlib.Order (12): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `lt_of_not_ge`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (16): `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `HasCompactSupport.add`, `HasCompactSupport.intro`, `IsCompact.of_isClosed_subset`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.mem_nhds_iff`, `closure_minimal`, `compact_open_separated_add_right`, `gt_mem_nhds`, `isClosed_tsupport`, `tendsto_const_nhds`, `tsupport.eq_1`, `tsupport_add`

The proof also uses 284 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
