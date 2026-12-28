---
note: "Brownian-Motion-Circle"
lean_digest: "sha256:cc79277b019da58839040c5ad527cdbb0432e1824d59d137d6c5260d05ef6049"
---

<!-- generated:start -->
# Proof of Brownian motion on the unit circle

The record of the Lean proof of [[Brownian-Motion-Circle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isContinuousItoProcess_brownian_circle`, in `AnalysisBase.Stochastic.BrownianMotionCircle`

## Prerequisites

### Used in the statement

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
- [[Mathlib-Lintegral]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Process]]
- [[Continuous-Ito-Process]]
- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Ito-Formula]]
- [[Ito-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.sum_congr`, `Finset.sum_const_zero`, `Pi.zero_apply`, `Right.add_pos_of_nonneg_of_pos`, `add_div`, `add_le_add`, `add_mul`, `div_le_iff₀`, `le_div_iff₀`, `le_self_add`, `mul_comm`, `mul_div_cancel_left₀`, `mul_le_mul'`, `mul_one`, `one_mul`, `sub_self`, `sub_zero`, `tsub_le_iff_left`, `zero_add`, `zero_div`, `zero_le`
- Mathlib.Analysis (13): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiffOn.continuousOn`, `Real.contDiff_cos`, `Real.contDiff_sin`, `Real.deriv_cos`, `Real.deriv_cos'`, `Real.deriv_sin`, `contDiff_snd`, `deriv.fun_neg`, `derivWithin_fun_const`, `enorm_zero`, `tendsto_const_div_atTop_nhds_zero_nat`
- Mathlib.Basic (5): `ENNReal.mul_lt_top`, `ENNReal.ofReal_lt_top`, `ENNReal.zero_ne_top`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`
- Mathlib.Data (26): `Finset.card_pos`, `Finset.le_max'`, `Finset.max'_le`, `Finset.mem_coe`, `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_range`, `Finset.mem_union`, `Finset.mem_union_right`, `Finset.min'_le`, `Finset.orderEmbOfFin_last`, `Finset.orderEmbOfFin_mem`, `Finset.orderEmbOfFin_zero`, `Finset.range_orderEmbOfFin`, `Finset.sup_le`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_succ`, `Nat.cast_zero`, `Nat.find_min`, `Nat.find_spec`, `Nat.mono_cast`, `Set.mem_univ`
- Mathlib.MeasureTheory (15): `Continuous.measurable`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_const`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `measurableSet_Ici`, `measurable_coe_nnreal_real`, `measurable_const`, `measurable_fst`, `measure_Icc_lt_top`
- Mathlib.Order (23): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `OrderEmbedding.monotone`, `Set.mem_Ici`, `inf_of_le_left`, `le_antisymm`, `le_max_right`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_lt`, `max_eq_left`, `min_self`, `ne_of_gt`, `not_le`, `not_lt`, `sup_of_le_left`
- Mathlib.Probability (1): `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`
- Mathlib.Topology (15): `Continuous.comp`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.prodMk_right`, `Continuous.snd`, `Continuous.sup`, `ContinuousOn.comp_continuous`, `NNReal.continuous_coe`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `eVariationOn.constant_on`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 391 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
