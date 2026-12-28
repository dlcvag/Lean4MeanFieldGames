---
note: "Lebesgue-Points-Lp"
lean_digest: "sha256:42524bfb7fe8c20ea1452d4d71c337be4f81c48d82bfe818c91e058a146e17d5"
---

<!-- generated:start -->
# Proof of Lebesgue points of locally L^p functions for locally finite Borel measures

The record of the Lean proof of [[Lebesgue-Points-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.ae_tendsto_average_norm_sub_rpow`, in `AnalysisBase.Lp.LebesgueBesicovitch`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Lebesgue-Besicovitch-Closed-Balls]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_zero`, `add_nonneg`, `div_one`, `inv_nonneg`, `inv_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `smul_nonneg`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (14): `Continuous.norm`, `Continuous.rpow_const`, `NNReal.coe_rpow`, `NNReal.rpow_add_le_mul_rpow_add_rpow`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_sub`, `Real.zero_rpow`, `enorm_ne_top`, `norm_nonneg`, `norm_sub_le_norm_sub_add_norm_sub`, `norm_sub_rev`
- Mathlib.Basic (2): `ENNReal.ofReal_ne_top`, `ENNReal.toReal_ofReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (17): `IsCompact.measure_lt_top`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.locallyIntegrable_iff`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.memLp_const`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setIntegral_const`
- Mathlib.Order (11): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (11): `Continuous.mul`, `Continuous.sub`, `DenseRange.exists_mem_open`, `Filter.Tendsto.add_const`, `Filter.Tendsto.const_mul`, `Rat.denseRange_cast`, `continuous_const`, `continuous_id`, `gt_mem_nhds`, `isOpen_Iio`, `tendsto_order`

The proof also uses 309 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
