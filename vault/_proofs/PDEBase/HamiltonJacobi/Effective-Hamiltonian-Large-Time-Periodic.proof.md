---
note: "Effective-Hamiltonian-Large-Time-Periodic"
lean_digest: "sha256:f4461a65fb5af197847f01d678e68fcc925b69f3440a6dfc00efff592210e3d9"
---

<!-- generated:start -->
# Proof of Periodicity of the large-time cell evolution

The record of the Lean proof of [[Effective-Hamiltonian-Large-Time-Periodic]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Existence-Uniqueness-No-Structure]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_le`, `abs_zero`, `add_sub_add_right_eq_sub`, `add_sub_cancel_right`, `map_sub`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (20): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub_const`, `LinearIsometryEquiv.norm_map`, `PiLp.ext`, `PiLp.norm_apply_le`, `contDiff_const`, `contDiff_id`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `hasFDerivAt_id`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `norm_add_le`
- Mathlib.Basic (1): `NNReal.coe_one`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (17): `Eq.le`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.Ioo_subset_Ioi_self`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`
- Mathlib.Topology (37): `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `dist_comm`, `dist_sub_right`, `eventually_nhdsWithin_of_forall`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_le_nhds`, `tendsto_nhdsWithin_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 290 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
