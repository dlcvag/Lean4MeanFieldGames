---
note: "Euclidean-L1-Norming-Field"
lean_digest: "sha256:e04b42412f42a8600579e2f7094236f69451356859c78b7410366fab0b97b0e2"
---

<!-- generated:start -->
# Proof of Norming field for pairs of integrable functions

The record of the Lean proof of [[Euclidean-L1-Norming-Field]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_norming_field`, in `AnalysisBase.Lp.NormingField`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (43): `Pi.zero_apply`, `Real.ringHom_apply`, `Submodule.mem_sup_right`, `Submodule.neg_mem`, `Submodule.smul_mem`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `add_comm`, `add_neg_cancel`, `add_nonneg`, `add_zero`, `div_le_one`, `div_nonneg`, `div_one`, `div_zero`, `le_abs_self`, `map_add`, `map_neg`, `mul_eq_zero`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pow`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_eq_zero_iff`, `pow_pos`, `smul_add`, `smul_smul`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `two_ne_zero`, `zero_add`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (14): `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_left`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_zero`, `exists_extension_of_le_sublinear`, `norm_mul`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (2): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.one_lt_top`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`
- Mathlib.LinearAlgebra (4): `LinearPMap.supSpanSingleton_apply_mk`, `LinearPMap.supSpanSingleton_apply_smul_self`, `Submodule.mem_span_singleton`, `Submodule.mem_sup`
- Mathlib.MeasureTheory (51): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `Continuous.comp_aestronglyMeasurable`, `Measurable.aemeasurable`, `Measurable.coe_nnreal_ennreal`, `Measurable.comp_aemeasurable`, `Measurable.fst`, `Measurable.fun_add`, `Measurable.fun_div`, `Measurable.pow_const`, `Measurable.snd`, `Measurable.sqrt`, `Measurable.sub_const`, `Measurable.sup_const`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.coeFn_toL1`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_of_top_right`, `MeasureTheory.Integrable.sub`, `MeasureTheory.L1.integrable_coeFn`, `MeasureTheory.L1.norm_eq_integral_norm`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_neg`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.exists_pos_lintegral_lt_of_sigmaFinite`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `measurable_id'`
- Mathlib.Order (25): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `ciInf_le`, `exists_lt_of_ciInf_lt`, `le_antisymm`, `le_ciInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_of_not_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `max_le`, `ne_of_gt`, `sup_of_le_right`

The proof also uses 418 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
