---
note: "Nemytskii-Continuous"
lean_digest: "sha256:c884e324428aa2b2dd66e2a06e1dc36af175657a5ba1b9ea5d31bafd8d1dfdde"
---

<!-- generated:start -->
# Proof of Nemytskii operators are continuous

The record of the Lean proof of [[Nemytskii-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_nemytskii`, in `AnalysisBase.Lp.Nemytskii`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.sum_eq_single`, `Pi.add_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_sub`, `add_comm`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_zero`, `div_div_cancel₀`, `div_pos`, `inv_pos`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `one_div`, `sub_self`, `two_mul`, `zero_le_two`, `zero_lt_one`
- Mathlib.Analysis (18): `ENNReal.continuous_rpow_const`, `ENNReal.rpow_le_rpow`, `ENNReal.zero_rpow_of_pos`, `Real.continuous_rpow_const`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `continuous_enorm`, `enorm_le_iff_norm_le`, `enorm_ne_top`, `enorm_zero`, `norm_le_insert'`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (6): `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.toReal_ofReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (33): `AEMeasurable.pow_const`, `Finset.aestronglyMeasurable_fun_sum`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.AEStronglyMeasurable.sup`, `MeasureTheory.MemLp.abs`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.MemLp.sub`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `MeasureTheory.TendstoInMeasure.comp`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_mono`, `MeasureTheory.eLpNorm_norm_rpow`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence'`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (21): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.tendsto_of_subseq_tendsto`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `StrictMono.tendsto_atTop`, `bot_le`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `max_choice`, `max_le`, `max_self`, `ne_of_gt`
- Mathlib.Topology (8): `Continuous.tendsto`, `ENNReal.Tendsto.const_mul`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.max`, `Filter.Tendsto.sub`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 268 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
