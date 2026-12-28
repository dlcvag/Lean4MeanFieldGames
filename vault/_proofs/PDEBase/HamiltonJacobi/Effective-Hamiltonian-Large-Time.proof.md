---
note: "Effective-Hamiltonian-Large-Time"
lean_digest: "sha256:3b119df90ec45973cf2453759b9edff8ded66039a63af95c50739f9508e6cc46"
---

<!-- generated:start -->
# Proof of The effective Hamiltonian as the large-time average of the Cauchy problem

The record of the Lean proof of [[Effective-Hamiltonian-Large-Time]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.abs_add_effectiveHamiltonian_mul_le`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`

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
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Comparison-With-Static-Lipschitz-Function]]
- [[Effective-Hamiltonian-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_div`, `abs_le`, `abs_neg`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_one`, `mul_neg`, `mul_one`, `neg_div`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `zero_add`
- Mathlib.Analysis (7): `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `mem_ball_zero_iff`, `norm_add_le`, `norm_sub_le`
- Mathlib.Basic (1): `Real.le_coe_toNNReal`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (21): `Filter.Tendsto.eventually`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Ioi_self`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (34): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 318 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
