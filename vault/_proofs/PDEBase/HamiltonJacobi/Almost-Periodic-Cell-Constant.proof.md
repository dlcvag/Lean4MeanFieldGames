---
note: "Almost-Periodic-Cell-Constant"
lean_digest: "sha256:6f41937b3ddd750642093878f005ba2cd87294b3865a6eb14a80cf2a09630845"
---

<!-- generated:start -->
# Proof of Existence and uniqueness of the almost periodic cell constant

The record of the Lean proof of [[Almost-Periodic-Cell-Constant]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.existsUnique_isAlmostPeriodicCellConstant`, in `PDEBase.HamiltonJacobi.AlmostPeriodicCell`
- `PDEBase.HamiltonJacobi.isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicCell`
- `PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant`, in `PDEBase.HamiltonJacobi.AlmostPeriodicCell`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Almost-Periodic-Approximate-Corrector]]
- [[Almost-Periodic-Hamiltonian]]
- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]
- [[Perron-Static-Subsolutions]]
- [[Perron-Static-Supremum]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Almost-Periodic-Discounted-Oscillation]]
- [[Perron-Static-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_div`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `abs_sub`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_div_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `half_pos`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `lt_div_iff₀`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_neg_of_pos_of_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `zero_add`
- Mathlib.Analysis (9): `Real.norm_eq_abs`, `contDiffOn_const`, `fderiv_const_apply`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (2): `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_compl_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (24): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `le_ciInf`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (36): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.add`, `Filter.Tendsto.add`, `Iio_mem_nhds`, `IsOpen.mem_nhds`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_mem_nhds`, `Metric.isBounded_Icc`, `Metric.isBounded_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.continuous`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuous_const`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `tendsto_subseq_of_bounded`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 434 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
