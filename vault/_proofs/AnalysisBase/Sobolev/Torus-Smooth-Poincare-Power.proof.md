---
note: "Torus-Smooth-Poincare-Power"
lean_digest: "sha256:01f219119c1e40687a4da386b529bc594378af872f3baaf4c7bbed8b6ce8e46d"
---

<!-- generated:start -->
# Proof of Poincaré inequality in power form for smooth periodic functions

The record of the Lean proof of [[Torus-Smooth-Poincare-Power]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power`, in `AnalysisBase.Sobolev.TorusPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_range_sub`, `add_assoc`, `add_zero`, `inv_mul_cancel₀`, `mul_le_mul_right`, `mul_one`, `neg_eq_zero`, `one_div`, `one_mul`, `one_smul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (37): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv_one`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.differentiable_one`, `ContDiff.of_le`, `ContDiff.smul`, `Continuous.clm_apply`, `Continuous.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.one_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.rpow_sum_le_const_mul_sum_rpow`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.continuous_apply`, `PiLp.ext`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `contDiff_const`, `contDiff_id`, `enorm_sub_rev`, `fderiv_comp_add_right`, `hasDerivAt_id`, `norm_nonneg`, `norm_sum_le`, `ofReal_norm`
- Mathlib.Basic (4): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_one`, `ENNReal.ofReal_sum_of_nonneg`, `Real.HolderConjugate.conjExponent`
- Mathlib.Data (7): `Fin.sum_univ_eq_sum_range`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.univ_inter`, `zsmul_eq_mul`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (54): `AddCircle.measurePreserving_mk`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.lintegral_prod_right'`, `Measurable.of_eval`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.smul_const`, `Measurable.sub`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add_left_eq_self`, `MeasureTheory.integral_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_add_right_eq_self`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `Real.volume_Ioc`, `aemeasurable_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_prodMk_left`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Order (13): `Filter.Eventually.of_forall`, `LE.le.eventuallyLE`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc`, `eq_or_lt_of_le`, `le_min`, `le_of_lt`, `lt_of_le_of_ne`, `max_le`
- Mathlib.Topology (12): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.smul`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 429 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
