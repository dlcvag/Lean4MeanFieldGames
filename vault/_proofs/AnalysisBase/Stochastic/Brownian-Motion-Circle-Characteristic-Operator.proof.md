---
note: "Brownian-Motion-Circle-Characteristic-Operator"
lean_digest: "sha256:36826690765eb47aede0052b107bc5bfefe71939fadc30082cb78aa3f5df3bca"
---

<!-- generated:start -->
# Proof of The characteristic operator of Brownian motion on a circle

The record of the Lean proof of [[Brownian-Motion-Circle-Characteristic-Operator]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isItoDiffusion_brownian_circle`, in `AnalysisBase.Stochastic.CharacteristicOperatorCircle`
- `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_brownian_circle`, in `AnalysisBase.Stochastic.CharacteristicOperatorCircle`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Ito-Class]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion-Multidim]]
- [[First-Exit-Time]]
- [[Mathlib-Lintegral]]
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Diffusion]]
- [[Mathlib-Integrable]]
- [[Ito-Diffusion-Characteristic-Operator]]

### Used only in the proof

- [[Notation]]
- [[Ito-Class-W]]
- [[Ito-Process]]
- [[Continuous-Ito-Process]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Diffusion-Generator]]

## Theorems used in the proof

- [[Ito-Diffusion-Characteristic-Operator-Formula]]
- [[Ito-Formula]]
- [[Ito-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Fin.sum_univ_two`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `Finset.sum_singleton`, `Pi.zero_apply`, `Right.add_pos_of_nonneg_of_pos`, `add_div`, `add_le_add`, `add_mul`, `div_le_iff₀`, `le_div_iff₀`, `le_self_add`, `mul_comm`, `mul_div_cancel_left₀`, `mul_le_mul'`, `mul_neg`, `mul_one`, `neg_add_rev`, `neg_mul`, `neg_neg`, `neg_smul`, `one_div`, `one_mul`, `one_smul`, `smul_sub`, `sq_abs`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `tsub_le_iff_left`, `zero_add`, `zero_div`, `zero_le`
- Mathlib.Analysis (41): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.continuousOn`, `EuclideanSpace.norm_eq`, `EuclideanSpace.real_norm_sq_eq`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_add`, `IsSymmSndFDerivAt.eq`, `PiLp.continuous_apply`, `PiLp.continuous_toLp`, `Real.contDiff_cos`, `Real.contDiff_sin`, `Real.cos_zero`, `Real.hasDerivAt_cos`, `Real.hasDerivAt_sin`, `Real.norm_ofNat`, `Real.sin_sq_add_cos_sq`, `Real.sin_zero`, `WithLp.measurable_ofLp`, `WithLp.measurable_toLp`, `contDiff_const`, `contDiff_snd`, `derivWithin_fun_const`, `differentiableAt_const`, `enorm_zero`, `fderiv_clm_apply`, `fderiv_fun_const`, `minSmoothness_of_isRCLikeNormedField`, `norm_div`, `norm_neg`, `norm_nonneg`, `norm_smul`, `ofReal_norm`, `tendsto_const_div_atTop_nhds_zero_nat`
- Mathlib.Basic (6): `ENNReal.mul_lt_top`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_pow`, `ENNReal.zero_ne_top`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`
- Mathlib.Data (30): `Finset.card_pos`, `Finset.card_singleton`, `Finset.le_max'`, `Finset.max'_le`, `Finset.mem_coe`, `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_range`, `Finset.mem_union`, `Finset.mem_union_right`, `Finset.min'_le`, `Finset.orderEmbOfFin_last`, `Finset.orderEmbOfFin_mem`, `Finset.orderEmbOfFin_zero`, `Finset.range_orderEmbOfFin`, `Finset.sup_le`, `Finset.univ_unique`, `Matrix.cons_val_fin_one`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_succ`, `Nat.cast_zero`, `Nat.find_min`, `Nat.find_spec`, `Nat.mono_cast`, `Set.ext`, `Set.mem_univ`
- Mathlib.MeasureTheory (21): `Continuous.measurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_const`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `Real.volume_Icc`, `comap_measurable`, `measurableSet_Ici`, `measurable_coe_nnreal_real`, `measurable_const`, `measurable_fst`, `measurable_pi_apply`, `measurable_pi_iff`, `measure_Icc_lt_top`
- Mathlib.Order (24): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `OrderEmbedding.monotone`, `Set.mem_Ici`, `inf_of_le_left`, `le_antisymm`, `le_max_right`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_lt`, `max_eq_left`, `min_self`, `ne_of_gt`, `not_le`, `not_lt`, `sup_of_le_left`
- Mathlib.Probability (3): `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.iIndepFun.isProbabilityMeasure`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (19): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.prodMk_right`, `Continuous.snd`, `Continuous.sup`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousOn.comp_continuous`, `NNReal.continuous_coe`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `continuous_pi`, `eVariationOn.constant_on`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 579 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
