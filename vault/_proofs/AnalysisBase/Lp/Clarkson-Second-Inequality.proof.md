---
note: "Clarkson-Second-Inequality"
lean_digest: "sha256:2a2024efe4f5ed89d99cb0fe6615d908180fc1572dfe740915e09f8aab9708a6"
---

<!-- generated:start -->
# Proof of Clarkson's second inequality

The record of the Lean proof of [[Clarkson-Second-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.clarkson_second`, in `AnalysisBase.Lp.ClarksonSecond`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (56): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.sub_apply`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_zero`, `add_comm`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_one`, `div_mul_cancel₀`, `div_nonneg`, `div_nonneg_iff`, `div_one`, `div_pos`, `div_self`, `eq_div_iff`, `inv_le_inv₀`, `inv_one`, `le_div_iff₀`, `le_inv_comm₀`, `le_of_mul_le_mul_left`, `mul_div_assoc`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_mul_cancel`, `one_div_one_div`, `one_le_div`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_eq_mul`, `sq_abs`, `sub_div`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_div`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (31): `Continuous.rpow_const`, `ENNReal.ofReal_rpow_of_nonneg`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.const_add`, `HasDerivAt.const_sub`, `HasDerivAt.rpow_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `Real.div_rpow`, `Real.enorm_eq_ofReal_abs`, `Real.geom_mean_le_arith_mean2_weighted`, `Real.hasDerivAt_rpow_const`, `Real.mul_rpow`, `Real.one_rpow`, `Real.rpow_add_one`, `Real.rpow_eq_zero`, `Real.rpow_le_rpow`, `Real.rpow_lt_rpow_of_exponent_gt`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_one_add'`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `Real.sqrt_sq_eq_abs`, `Real.zero_rpow`, `exists_hasDerivAt_eq_slope`, `exists_ratio_hasDerivAt_eq_ratio_slope`, `hasDerivAt_id`, `norm_nonneg`
- Mathlib.Basic (13): `ENNReal.ofNat_lt_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toReal_lt_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (16): `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.pow_const`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.eLpNorm_eq_eLpNorm'`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_rpow_enorm_eq_rpow_eLpNorm'`
- Mathlib.Order (19): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `not_le_of_gt`
- Mathlib.Topology (5): `Continuous.add`, `Continuous.continuousOn`, `Continuous.sub`, `continuous_const`, `continuous_id`

The proof also uses 385 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
