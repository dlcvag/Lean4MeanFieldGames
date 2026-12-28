---
note: "Minkowski-Integral-Inequality"
lean_digest: "sha256:e2ebef3a0d62d9bdce0a8207f137e681d8a4d29088083e1ce6887ca63532e711"
---

<!-- generated:start -->
# Proof of Minkowski's integral inequality

The record of the Lean proof of [[Minkowski-Integral-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lintegral_Lp_lintegral_le`, in `AnalysisBase.Lp.MinkowskiIntegral`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Set.indicator_le'`, `Set.indicator_le_indicator_of_subset`, `Set.indicator_mono`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `div_self`, `one_div`, `one_div_nonneg`, `one_div_pos`, `one_ne_zero`, `pos_iff_ne_zero`, `zero_le`, `zero_le_one`
- Mathlib.Analysis (9): `ENNReal.rpow_add`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.rpow_pos`, `ENNReal.zero_rpow_of_pos`, `Filter.Tendsto.ennrpow_const`
- Mathlib.Basic (8): `ENNReal.mul_le_mul_iff_left`, `ENNReal.mul_lt_top`, `ENNReal.natCast_lt_top`, `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.inv_add_inv_eq_one`, `Real.HolderConjugate.sub_one_pos`, `Real.HolderConjugate.symm`, `Real.HolderTriple.pos`
- Mathlib.Data (4): `Nat.cast_le`, `Nat.cast_one`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.MeasureTheory (25): `ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.indicator`, `Measurable.inf`, `Measurable.lintegral_prod_left'`, `Measurable.lintegral_prod_right'`, `Measurable.mul`, `Measurable.pow_const`, `MeasurableSet.prod`, `MeasureTheory.iUnion_spanningSets`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const''`, `MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone`, `MeasureTheory.measurableSet_spanningSets`, `MeasureTheory.measure_spanningSets_lt_top`, `MeasureTheory.monotone_spanningSets`, `measurable_const`, `measurable_fst`, `measurable_prodMk_left`, `measurable_prodMk_right`
- Mathlib.Order (19): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.congr'`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_iUnion`, `eq_or_lt_of_le`, `inf_le_inf_left`, `inf_le_left`, `le_max_left`, `le_max_right`, `le_refl`, `le_top`, `min_eq_left`
- Mathlib.Topology (4): `ENNReal.tendsto_nat_nhds_top`, `Filter.Tendsto.min`, `le_of_tendsto'`, `tendsto_const_nhds`

The proof also uses 179 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
