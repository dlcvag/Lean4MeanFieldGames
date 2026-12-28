---
note: "Almost-Periodic-Discounted-Oscillation"
lean_digest: "sha256:9de7f41562ee0aa2d7de21d4f232cbecb23954ae501f54aab7410d1abbdd27ad"
---

<!-- generated:start -->
# Proof of Oscillation of almost periodic discounted solutions vanishes in the limit

The record of the Lean proof of [[Almost-Periodic-Discounted-Oscillation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small`, in `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted`
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendsto_discounted_osc`, in `PDEBase.HamiltonJacobi.AlmostPeriodicDiscounted`

## Prerequisites

### Used in the statement

- [[Almost-Periodic-Hamiltonian]]
- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Static-Viscosity-Comparison-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (53): `Right.add_pos_of_nonneg_of_pos`, `abs_div`, `abs_le`, `abs_mul`, `abs_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_sub_le`, `abs_zero`, `add_halves`, `add_le_add`, `add_lt_add`, `add_nonneg`, `add_pos'`, `add_right_comm`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `half_pos`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_neg_of_pos_of_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `two_mul`, `zero_add`
- Mathlib.Analysis (20): `LipschitzWith.neg`, `Real.norm_eq_abs`, `contDiffOn_const`, `dist_eq_norm`, `dist_le_norm_add_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_const_apply`, `inner_neg_left`, `inner_smul_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_compl_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (28): `Eq.trans_le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.mem_Ioi`, `StrictMono.tendsto_atTop`, `ciSup_le`, `le_ciInf`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (49): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.dist_coe_le_dist`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.add`, `Continuous.comp`, `Continuous.prodMk`, `Continuous.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.mul_const`, `IsCompact.tendsto_subseq`, `IsOpen.mem_nhds`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.eventually_nhds_iff`, `Metric.isBounded_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall_self`, `Metric.tendsto_atTop`, `Metric.tendsto_nhdsWithin_nhds`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuous_const`, `continuous_fst`, `continuous_snd`, `dist_add_right`, `dist_comm`, `dist_triangle`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 456 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
