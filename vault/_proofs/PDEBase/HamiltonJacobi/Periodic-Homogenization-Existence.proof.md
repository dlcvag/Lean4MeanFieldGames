---
note: "Periodic-Homogenization-Existence"
lean_digest: "sha256:5fac817748aac8f92c28e6a6e243bdfe9a039d61883d441093c596849c11edda"
---

<!-- generated:start -->
# Proof of Theorem 4.7, periodic homogenization of the Cauchy problem, under the book's hypotheses

The record of the Lean proof of [[Periodic-Homogenization-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.homogenization_cauchy_of_lipschitz_data`, in `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Mathlib-Strong-Dual]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Effective-Equation-Unique-Lipschitz]]
- [[Periodic-Homogenization-Cauchy]]
- [[Periodic-Homogenization-Oscillating-Uniform]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Nat.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_of_nonneg`, `add_nonneg`, `div_pos`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_neg_of_pos`, `one_mul`, `one_pos`, `smul_apply`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (13): `LinearIsometryEquiv.norm_map`, `PiLp.norm_apply_le`, `Real.le_norm_self`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_fst_le`, `norm_snd_le`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (3): `NNReal.coe_one`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (11): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.Subset.rfl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.Order (24): `Filter.Eventually.exists`, `Filter.Frequently.and_eventually`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.exists_seq_forall_of_frequently`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Ioi_self`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (61): `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.dist_coe_le_dist`, `Continuous.continuousOn`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.uniformContinuous`, `ContinuousOn.continuousAt`, `Filter.Tendsto.abs`, `Filter.Tendsto.sub`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.continuousOn_iff`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `LipschitzWith.uniformEquicontinuous`, `Metric.ball_subset_closedBall`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoUniformlyOn.mono`, `TendstoUniformlyOn.tendsto_at`, `UniformContinuous.comp`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `UniformEquicontinuous.equicontinuous`, `dist_comm`, `dist_nonneg`, `dist_sub_right`, `isCompact_iff_compactSpace`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto'`, `prod_mem_nhds`, `self_mem_nhdsWithin`, `subset_closure`, `tendstoLocallyUniformlyOn_iff_forall_isCompact`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_pi_nhds`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 387 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
