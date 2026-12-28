---
note: "Almost-Periodic-Effective-Hamiltonian-Inf-Sup"
lean_digest: "sha256:7557dcf567edf18978f5104c6896b9048f07700fd3e138e1976e6630a39b9d03"
---

<!-- generated:start -->
# Proof of Inf and sup formulas for the almost periodic effective Hamiltonian

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isLUB_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isGLB_almostPeriodicEffectiveHamiltonian_lipschitz`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`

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

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Almost-Periodic-Cell-Constant]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_div_iff₀`, `div_mul_eq_mul_div`, `div_pos`, `inv_nonneg`, `inv_pos`, `le_of_forall_pos_le_add`, `lt_div_iff₀`, `mul_comm`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `neg_neg_of_pos`, `neg_zero`, `one_pos`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `zero_add`
- Mathlib.Analysis (4): `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`
- Mathlib.Basic (2): `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.mem_ofPred_eq`
- Mathlib.Order (14): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `not_lt`
- Mathlib.Topology (25): `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.isBounded_iff_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.continuous`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuous_const`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 309 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
