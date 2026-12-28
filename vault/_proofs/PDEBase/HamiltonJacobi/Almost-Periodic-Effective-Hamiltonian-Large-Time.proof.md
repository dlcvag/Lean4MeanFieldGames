---
note: "Almost-Periodic-Effective-Hamiltonian-Large-Time"
lean_digest: "sha256:04cb1bec18b343b2f4c1c0dc15602eefbb47a18ec54f7bb64c5f68d232acd60b"
---

<!-- generated:start -->
# Proof of The almost periodic effective Hamiltonian as a large-time average

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Large-Time]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendstoUniformly_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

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
- [[Almost-Periodic-Cell-Constant]]
- [[Comparison-With-Static-Lipschitz-Function]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `abs_div`, `abs_le`, `abs_neg`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_one`, `half_pos`, `mul_neg`, `mul_one`, `neg_div`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `zero_add`
- Mathlib.Analysis (5): `dist_zero_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`
- Mathlib.Basic (1): `Real.le_coe_toNNReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Ioi_self`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (23): `Bornology.IsBounded.subset_closedBall`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.continuous`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 315 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
