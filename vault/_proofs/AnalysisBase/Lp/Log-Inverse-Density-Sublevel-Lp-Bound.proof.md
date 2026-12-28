---
note: "Log-Inverse-Density-Sublevel-Lp-Bound"
lean_digest: "sha256:19a2a9fdcabd65cac8fd43ff9d4db4baa5c43e4c51d3d66bbe80e37bd5ed9188"
---

<!-- generated:start -->
# Proof of Sublevel Lp bound for log(1/m) via Jensen's inequality

The record of the Lean proof of [[Log-Inverse-Density-Sublevel-Lp-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_setIntegral_log_inv_rpow_le`, in `AnalysisBase.Lp.RegularityInequalities`
- `AnalysisBase.Lp.exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le`, in `AnalysisBase.Lp.RegularityInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[ConcaveOn-Log-Rpow]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Right.add_pos_of_nonneg_of_pos`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_zero`, `div_div_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_neg_of_pos`, `one_div_mul_cancel`, `one_div_pos`, `one_le_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_nonneg`, `sub_eq_zero_of_eq`, `zero_le_two`, `zero_lt_one`, `zero_lt_two`
- Mathlib.Analysis (16): `ConcaveOn.le_map_integral`, `ContinuousOn.rpow_const`, `Real.continuousOn_log`, `Real.exp_pos`, `Real.log_le_log`, `Real.log_le_rpow_div`, `Real.log_mul`, `Real.log_nonneg`, `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.one_lt_exp_iff`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (20): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.log`, `AEMeasurable.nullMeasurableSet_preimage`, `AEMeasurable.pow_const`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aemeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.sup`, `MeasureTheory.ae_restrict_mem₀`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_le_integral`, `measurableSet_Iic`
- Mathlib.Order (18): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_cases`, `max_le`, `ne_of_gt`
- Mathlib.Topology (2): `ContinuousOn.mono`, `isClosed_Ici`

The proof also uses 315 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
