---
note: "Lp-Cutoff-Continuous-Approx"
lean_digest: "sha256:181db92b34cdfbc4ce8c8d78195e7656b202f7ce22badb35f28d4928d6152194"
---

<!-- generated:start -->
# Proof of Continuous approximation with a prescribed trace on a null closed set

The record of the Lean proof of [[Lp-Cutoff-Continuous-Approx]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_continuous_tendsto_ae_eqOn_of_measure_zero`, in `AnalysisBase.Lp.CutoffContinuousApprox`
- `AnalysisBase.Lp.continuous_infDist_cutoff`, in `AnalysisBase.Lp.CutoffContinuousApprox`
- `AnalysisBase.Lp.infDist_cutoff_nonneg`, in `AnalysisBase.Lp.CutoffContinuousApprox`
- `AnalysisBase.Lp.infDist_cutoff_le_one`, in `AnalysisBase.Lp.CutoffContinuousApprox`
- `AnalysisBase.Lp.infDist_cutoff_of_mem`, in `AnalysisBase.Lp.CutoffContinuousApprox`
- `AnalysisBase.Lp.eventually_infDist_cutoff_eq_zero`, in `AnalysisBase.Lp.CutoffContinuousApprox`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `add_le_add`, `add_nonneg`, `add_zero`, `div_lt_iff₀`, `div_pos`, `exists_nat_gt`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (2): `Real.norm_eq_abs`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (3): `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.one_ne_top`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `Measurable.aestronglyMeasurable`, `MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_iff`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne'`, `bot_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `min_eq_left`, `min_le_right`, `sup_of_le_right`
- Mathlib.Topology (17): `BoundedContinuousFunction.continuous`, `Continuous.add`, `Continuous.comp`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.sub`, `Continuous.tendsto`, `ENNReal.tendsto_ofReal`, `IsClosed.notMem_iff_infDist_pos`, `Metric.continuous_infDist_pt`, `Metric.infDist_nonneg`, `Metric.infDist_zero_of_mem`, `continuous_const`, `continuous_id`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 239 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
