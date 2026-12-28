---
note: "AG-Dense-Energy-Reduction"
lean_digest: "sha256:e3329504f286aae7489caa5fd91e7683f7ad8fc06f1963a5af8fdda56c07f085"
---

<!-- generated:start -->
# Proof of The total collision functional of a dense flow is J (Section 4.2)

The record of the Lean proof of [[AG-Dense-Energy-Reduction]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.tendsto_influx_div_perpGrad`, in `Papers.AshrafyanGomes2026.InfluxPerpGrad`
- `CrowdCollision.influxDensity_perpGrad`, in `Papers.AshrafyanGomes2026.DenseReduction`
- `CrowdCollision.totalCollision_perpGrad`, in `Papers.AshrafyanGomes2026.DenseReduction`
- `CrowdCollision.denseEnergy_eq_symGrad`, in `Papers.AshrafyanGomes2026.DenseReduction`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[AG-TD2-Pointwise]]
- [[Mathlib-Integral]]
- [[AG-Collision-Intensity]]
- [[AG-Unit-Vector]]
- [[AG-Influx]]
- [[AG-Influx-Density]]
- [[AG-Symmetric-Velocity-Gradient]]

### Used only in the proof

- [[Notation]]
- [[AG-Collision-Integral]]

## Theorems used in the proof

- [[AG-Dense-Energy-Density]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `Fin.sum_univ_two`, `Finset.sum_congr`, `abs_add_le`, `abs_div`, `abs_max_sub_max_le_abs`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `add_apply`, `add_le_add`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_one`, `div_pos`, `map_add`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_max_of_nonneg`, `mul_neg`, `mul_one`, `mul_pos`, `neg_apply`, `one_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_apply`, `sub_zero`, `zero_add`
- Mathlib.Analysis (39): `Asymptotics.IsLittleO.def`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.clm_apply`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn_fderiv_of_isOpen`, `ContDiffOn.fderiv_of_isOpen`, `ContDiffOn.mono`, `ContinuousOn.clm_apply`, `ContinuousOn.sqrt`, `DifferentiableAt.clm_apply`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.neg`, `DifferentiableAt.prodMk`, `HasFDerivAt.fderiv`, `HasFDerivAt.isLittleO`, `HasFDerivAt.neg`, `HasFDerivAt.prodMk`, `Prod.norm_def`, `Real.abs_cos_le_one`, `Real.abs_sin_le_one`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.sqrt_div'`, `Real.sqrt_pos_of_pos`, `contDiffOn_const`, `differentiableAt_const`, `dist_eq_norm`, `fderiv_clm_apply`, `fderiv_fun_const`, `fderiv_neg`, `minSmoothness_of_isRCLikeNormedField`, `norm_fst_le`, `norm_nonneg`, `norm_smul`, `norm_snd_le`
- Mathlib.Data (4): `Matrix.cons_val_fin_one`, `Matrix.empty_val'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Matrix.cons_val'`, `Matrix.ext`
- Mathlib.MeasureTheory (10): `Continuous.intervalIntegrable`, `ContinuousOn.integrableOn_compact`, `IsOpen.measurableSet`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.setIntegral_congr_fun`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (16): `Eq.trans_le`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans_le`, `le_of_lt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `max_le`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (35): `Bornology.IsBounded.isCompact_closure`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_smul`, `Continuous.fst`, `Continuous.max`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousOn.add`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.pow`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `Ioo_mem_nhdsGT`, `IsOpen.mem_nhds`, `Metric.eventually_nhds_iff`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.tendsto_nhds`, `Real.dist_eq`, `continuousOn_const`, `continuous_add`, `continuous_const`, `continuous_id'`, `continuous_mul`, `subset_closure`

The proof also uses 483 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
