---
note: "Torus-Poincare-Wirtinger"
lean_digest: "sha256:63f77ffefd60ea32c1e9f414ac2018b2b5b275a801bf679903059cfc96fb1448"
---

<!-- generated:start -->
# Proof of Poincaré–Wirtinger inequality for smooth periodic functions

The record of the Lean proof of [[Torus-Poincare-Wirtinger]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare`, in `AnalysisBase.Sobolev.TorusPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Torus-Smooth-Poincare-Power]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `CharP.cast_eq_zero`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_range_sub`, `add_assoc`, `add_zero`, `mul_assoc`, `mul_le_mul'`, `mul_le_mul_right`, `mul_one`, `mul_one_div_cancel`, `neg_eq_zero`, `nsmul_eq_mul`, `one_div_mul_cancel`, `one_div_nonneg`, `one_mul`, `one_smul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_le`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (36): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv_one`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.differentiable_one`, `ContDiff.of_le`, `ContDiff.smul`, `Continuous.clm_apply`, `Continuous.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.continuous_apply`, `PiLp.ext`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `contDiff_const`, `contDiff_id`, `enorm_sub_rev`, `fderiv_comp_add_right`, `hasDerivAt_id`, `norm_nonneg`, `norm_sum_le`, `ofReal_norm`
- Mathlib.Basic (5): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_one`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.toReal_mono`, `eq_or_ne`
- Mathlib.Data (9): `Fin.sum_univ_eq_sum_range`, `Finset.univ_eq_empty`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.one_le_cast`, `Set.mem_univ`, `Set.univ_inter`, `zsmul_eq_mul`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (57): `AddCircle.measurePreserving_mk`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Measurable.add`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.lintegral_prod_right'`, `Measurable.of_eval`, `Measurable.prodMk`, `Measurable.smul_const`, `Measurable.sub`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.ae_ae_comm`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add_left_eq_self`, `MeasureTheory.integral_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `Real.volume_Ioc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `measurableSet_le`, `measurable_const`, `measurable_fst`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Order (16): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eventuallyLE`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc`, `le_min`, `le_of_lt`, `le_refl`, `lt_of_le_of_ne`, `max_le`
- Mathlib.Topology (12): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.smul`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 458 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
