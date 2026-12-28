---
note: "Effective-Hamiltonian-Large-Time-Existence"
lean_digest: "sha256:9c8fcf5a72873c1a7cbecddc9072e28d567aca9a7a84f8a03d0e4006a67b9071"
---

<!-- generated:start -->
# Proof of Theorem 4.12 with the solution constructed

The record of the Lean proof of [[Effective-Hamiltonian-Large-Time-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`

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
- [[Effective-Hamiltonian-Large-Time]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_le`, `abs_of_nonneg`, `abs_zero`, `add_nonneg`, `add_sub_cancel_left`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_neg_of_pos`, `one_mul`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (14): `LinearIsometryEquiv.norm_map`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `contDiff_const`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_fun_const`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`, `norm_zero`
- Mathlib.Basic (2): `NNReal.coe_one`, `Real.coe_toNNReal`
- Mathlib.Data (9): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.Subset.rfl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (16): `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.Ioo_subset_Ioi_self`, `Set.mem_Ioi`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`
- Mathlib.Topology (38): `Bornology.IsBounded.subset`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMaxOn.mono`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsLocalMinOn.mono`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.isBounded_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_univ`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 287 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
