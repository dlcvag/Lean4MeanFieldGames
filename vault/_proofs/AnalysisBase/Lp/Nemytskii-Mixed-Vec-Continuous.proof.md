---
note: "Nemytskii-Mixed-Vec-Continuous"
lean_digest: "sha256:fb04a464b079f1517950f9e14006f8f9e1d5a21f2036ea02e0de21b016aeb231"
---

<!-- generated:start -->
# Proof of Continuity of vector-valued two-exponent Nemytskii operators

The record of the Lean proof of [[Nemytskii-Mixed-Vec-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_nemytskii_mixed_vec`, in `AnalysisBase.Lp.NemytskiiMixed`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

- [[Dominated-Subsequence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Finset.sum_eq_single`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_nonneg`, `add_zero`, `inv_pos`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `mul_div_cancel_left₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `neg_zero`, `one_div`, `one_zsmul`, `sub_self`, `sub_zero`, `two_mul`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (13): `ENNReal.continuous_rpow_const`, `ENNReal.rpow_le_rpow`, `ENNReal.zero_rpow_of_pos`, `Real.norm_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `continuous_enorm`, `enorm_le_iff_norm_le`, `enorm_zero`, `norm_add_le`, `norm_nonneg`, `norm_sub_le`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (5): `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.toReal_ofReal`
- Mathlib.MeasureTheory (28): `AEMeasurable.pow_const`, `Finset.aestronglyMeasurable_fun_sum`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.MemLp.abs`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.zero`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top`, `MeasureTheory.memLp_congr_ae`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence'`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (13): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.tendsto_of_subseq_tendsto`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `StrictMono.tendsto_atTop`, `le_of_lt`, `le_rfl`
- Mathlib.Topology (4): `Continuous.tendsto`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `tendsto_const_nhds`

The proof also uses 210 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
