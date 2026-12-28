---
note: "Torus-Rellich-Compactness"
lean_digest: "sha256:785460dde91e447d7301ec6a1cd235bf177a7cef8fd8a3404038e2b354f24555"
---

<!-- generated:start -->
# Proof of Rellich compactness on the torus

The record of the Lean proof of [[Torus-Rellich-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_rellich_compact`, in `AnalysisBase.Sobolev.TorusRellich`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Torus-Average-Convolution-Identification]]
- [[Torus-Sobolev-Translation-Estimate]]
- [[Torus-Sobolev-Graph-Norm]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Finset.sum_const`, `Finset.sum_le_sum`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_pos'`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_pos`, `div_self`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_sub`, `neg_zero`, `nsmul_eq_mul`, `one_mul`, `one_smul`, `smul_sub`, `sub_eq_add_neg`, `sub_nonpos`, `sub_zero`, `zero_div`, `zero_smul`
- Mathlib.Analysis (14): `Bornology.IsBounded.exists_pos_norm_le`, `Continuous.norm`, `ContinuousLinearMap.flip_apply`, `ContinuousLinearMap.lipschitzWith`, `HasCompactSupport.continuous_convolution_right`, `MeasureTheory.convolution_lsmul_swap`, `Real.norm_of_nonneg`, `dist_eq_norm`, `dist_zero_right`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (3): `ENNReal.HolderConjugate.one_le`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofReal`
- Mathlib.Data (8): `Fintype.card_fin`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.image_congr`, `Set.image_image`, `Set.mem_iUnion₂`, `Set.mem_image_of_mem`
- Mathlib.MeasureTheory (49): `BoundedContinuousFunction.coeFn_toLp`, `Continuous.compMeasurePreservingLp`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.lpPairing_eq_integral`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.smul_const`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.prod_mono`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_div`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_const`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `integral_smul_const`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.eventually`, `Filter.eventually_map`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `le_max_right`, `le_of_lt`, `le_rfl`, `le_top`, `lt_of_not_ge`, `max_eq_right`, `not_lt`, `sup_of_le_left`
- Mathlib.Topology (48): `BoundedContinuousFunction.arzela_ascoli`, `CompactSpace.uniformContinuous_of_continuous`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.dist`, `Continuous.div_const`, `Continuous.max`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.uniformContinuous`, `ContinuousMap.continuous`, `ContinuousMap.continuous_of_continuous_uncurry`, `ContinuousMap.norm_coe_le_norm`, `HasCompactSupport.of_compactSpace`, `Homeomorph.isOpenQuotientMap`, `IsCompact.totallyBounded`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.map_nhds_eq`, `IsOpenQuotientMap.piMap`, `LipschitzWith.isBounded_image`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_nhds_iff`, `Metric.totallyBounded_iff`, `Metric.uniformContinuous_iff`, `Metric.uniformEquicontinuous_iff`, `QuotientAddGroup.isOpenQuotientMap_mk`, `TotallyBounded.closure`, `TotallyBounded.image`, `TotallyBounded.isCompact_of_isClosed`, `TotallyBounded.subset`, `UniformEquicontinuous.equicontinuous`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_mul_const`, `continuous_snd`, `dist_sub_right`, `dist_triangle`, `gt_mem_nhds`, `isClosed_closure`, `isCompact_univ`, `subset_closure`

The proof also uses 482 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
