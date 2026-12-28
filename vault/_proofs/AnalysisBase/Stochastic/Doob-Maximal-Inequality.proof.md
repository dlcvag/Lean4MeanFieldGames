---
note: "Doob-Maximal-Inequality"
lean_digest: "sha256:854606666d191f7c810f19728ca15eb8e71556123c20678d1fcc3c736c97a688"
---

<!-- generated:start -->
# Proof of Doob's martingale inequality for continuous martingales

The record of the Lean proof of [[Doob-Maximal-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.doob_maximal_ineq`, in `AnalysisBase.Stochastic.DoobMaximal`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `CharP.cast_eq_zero`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Nat.floor_le`, `Nat.floor_le_of_le`, `Nat.lt_floor_add_one`, `abs_lt`, `add_div`, `div_eq_mul_one_div`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one_of_le₀`, `div_lt_iff₀`, `div_one`, `div_pos`, `eq_zero_or_pos`, `exists_pow_lt_of_lt_one`, `le_div_iff₀`, `lt_div_iff₀`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_div_cancel_right₀`, `mul_div_mul_right`, `mul_le_mul'`, `mul_le_of_le_one_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `one_div`, `one_div_pow`, `one_mul`, `pow_ne_zero`, `pow_pos`, `pow_succ`, `pow_succ'`, `pow_zero`, `two_ne_zero`, `zero_le`, `zero_le_one`
- Mathlib.Analysis (12): `Continuous.norm`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.toReal_rpow`, `Real.continuousAt_rpow_const`, `Real.continuous_rpow_const`, `Real.norm_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `norm_nonneg`, `ofReal_norm`, `toReal_enorm`
- Mathlib.Basic (12): `ENNReal.inv_mul_cancel`, `ENNReal.mul_top`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (8): `Finset.le_sup'_iff`, `Finset.mem_range`, `Finset.nonempty_range_add_one`, `Nat.cast_mul`, `Nat.cast_one`, `Nat.cast_pow`, `Nat.cast_zero`, `Set.mem_ofPred_eq`
- Mathlib.MeasureTheory (19): `Continuous.comp_stronglyMeasurable`, `Integrable.norm_condExp_rpow_le`, `Measurable.aemeasurable`, `Measurable.pow_const`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.enorm`, `MeasureTheory.StronglyMeasurable.mono`, `MeasureTheory.StronglyMeasurable.norm`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_condExp`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.lintegral_congr`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_ae`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_le_integral`, `Monotone.measure_iUnion`
- Mathlib.Order (24): `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iUnion`, `iSup_le`, `inf_of_le_left`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_iSup_iff`, `lt_of_not_ge`, `min_eq_left`, `min_le_min_right`, `min_le_right`, `min_self`, `monotone_nat_of_le_succ`
- Mathlib.Probability (5): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Martingale.condExp_ae_eq`, `MeasureTheory.Martingale.stronglyMeasurable`, `MeasureTheory.maximal_ineq`
- Mathlib.Topology (13): `ContinuousAt.div`, `ContinuousAt.tendsto`, `ENNReal.Tendsto.mul_const`, `ENNReal.tendsto_ofReal`, `Ioo_mem_nhdsLT`, `Metric.isOpen_iff`, `NNReal.dist_eq`, `continuousAt_const`, `continuous_const`, `dist_self`, `ge_of_tendsto`, `isOpen_lt`, `nhdsWithin_le_nhds`

The proof also uses 366 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
