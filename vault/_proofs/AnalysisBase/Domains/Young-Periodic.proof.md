---
note: "Young-Periodic"
lean_digest: "sha256:a631922e3df9f34a477a7d0eaa687b92185c4bb1569d5e13146ba1ea69faf06c"
---

<!-- generated:start -->
# Proof of Youngs inequality for a kernel and a periodic function

The record of the Lean proof of [[Young-Periodic]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.young_periodic`, in `AnalysisBase.Domains.PeriodicConvolution`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

## Theorems used in the proof

- [[Young-Convolution-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Int.ceil_eq_iff`, `add_comm`, `add_sub_cancel_right`, `add_zero`, `map_sub`, `mul_le_mul'`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_zero`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (12): `MeasureTheory.AEStronglyMeasurable.convolution`, `MeasureTheory.AEStronglyMeasurable.convolution_integrand_snd`, `MeasureTheory.ConvolutionExistsAt.integrable`, `PiLp.ext`, `Real.enorm_eq_ofReal`, `UnitAddTorus.measurePreserving_equivPiIoc`, `enorm_lt_top`, `enorm_smul`, `enorm_tsum_le_tsum_enorm`, `norm_nonneg`, `norm_norm`, `ofReal_norm`
- Mathlib.Basic (1): `ENNReal.ofReal_mul`
- Mathlib.Data (7): `Int.cast_add`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.disjoint_left`, `Set.eq_univ_of_forall`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_image_emb`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.measurePreserving_subtype_coe`
- Mathlib.MeasureTheory (64): `AEMeasurable.mul`, `AddCircle.measurable_mk'`, `Continuous.measurable`, `Homeomorph.measurableEmbedding`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.of_eval`, `MeasurableEmbedding.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.measurableSet_image`, `MeasurableEmbedding.memLp_map_measure_iff`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Lp.coeFn_tsum`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.enorm_toLp`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.AbsolutelyContinuous.refl`, `MeasureTheory.Measure.absolutelyContinuous_sum_left`, `MeasureTheory.Measure.le_sum`, `MeasureTheory.Measure.map_id`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.map_sum`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_iUnion`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.norm`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_of_all`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_mono_enorm_ae`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.hasFiniteIntegral_iff_enorm`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_sum_measure`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_congr_ae`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`, `measurable_pi_apply`
- Mathlib.Order (11): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `Ne.lt_top`, `Set.mem_iUnion`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`
- Mathlib.Topology (9): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `ContinuousLinearEquiv.continuous`, `ENNReal.le_tsum`, `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.tsum_mul_right`, `tsum_congr`, `tsum_nonneg`

The proof also uses 419 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
