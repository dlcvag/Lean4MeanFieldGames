---
note: "Weak-Limit-Of-AE-Limit"
lean_digest: "sha256:aa513ff6c3780d22e86e916df2721c5f4ceb3db921c0f89c0fdf16ccbea30052"
---

<!-- generated:start -->
# Proof of Bounded almost-everywhere convergent sequences converge weakly

The record of the Lean proof of [[Weak-Limit-Of-AE-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto`, in `AnalysisBase.Lp.AeLimits`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Unif-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Pi.sub_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `add_halves`, `add_le_add_left`, `add_lt_add_of_le_of_lt`, `add_nonneg`, `add_zero`, `div_lt_one`, `div_one`, `div_pos`, `div_self`, `div_zero`, `half_pos`, `inv_one`, `map_add`, `map_sub`, `mul_le_mul`, `mul_le_mul_of_nonneg_right`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_zero`, `zero_lt_one`, `zero_lt_two`
- Mathlib.Analysis (14): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `ENNReal.rpow_le_rpow`, `ENNReal.zero_rpow_of_pos`, `Filter.Tendsto.ennrpow_const`, `Real.norm_eq_abs`, `Real.rpow_one`, `dist_eq_norm`, `dist_zero_right`, `norm_mul`, `norm_nonneg`, `norm_sub_le`, `squeeze_zero_norm`
- Mathlib.Basic (12): `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ne_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.toReal_lt_toReal`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`, `ENNReal.zero_ne_top`, `eq_or_ne`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_ofPred_eq`, `Set.univ_inter`
- Mathlib.MeasureTheory (30): `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`, `MeasureTheory.Lp.induction`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.toLp_sub`, `MeasureTheory.UnifIntegrable.eq_1`, `MeasureTheory.UnifIntegrable.restrict`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.tendsto_Lp_finite_of_tendsto_ae`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `bot_le`, `iSup_le`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (9): `ENNReal.Tendsto.const_mul`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.add`, `Filter.Tendsto.mul_const`, `Metric.mem_closure_iff`, `Metric.tendsto_atTop`, `closure_subset_iff_isClosed`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 346 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
