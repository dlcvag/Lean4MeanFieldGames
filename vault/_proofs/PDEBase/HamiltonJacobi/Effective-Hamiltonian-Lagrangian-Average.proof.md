---
note: "Effective-Hamiltonian-Lagrangian-Average"
lean_digest: "sha256:1834c96162c7a03dc2432544c80ad83eb15ce111353cdeee318b42dbd69caa45"
---

<!-- generated:start -->
# Proof of The effective Hamiltonian as the large-time Lagrangian average (Theorem 4.16)

The record of the Lean proof of [[Effective-Hamiltonian-Lagrangian-Average]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_sSup_lagrangian_average`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]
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
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]
- [[Subdifferential]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

## Theorems used in the proof

- [[Legendre-Transform-Duality]]
- [[Lagrangian-Inherited-Properties]]
- [[Cauchy-Value-Viscosity-Solution]]
- [[Cauchy-Value-Zero-Data-Lipschitz]]
- [[Effective-Hamiltonian-Large-Time]]
- [[Lagrangian-Shift-Formula]]
- [[Periodic-Convex-Uniform-Superlinearity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_zero`, `add_smul`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_one`, `le_abs_self`, `le_div_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_one`, `neg_div`, `neg_le_abs`, `neg_le_neg`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_add`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (16): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `convex_univ`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_zero`, `real_inner_le_norm`
- Mathlib.Data (10): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.some_mem`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (8): `ContinuousLinearMap.integrable_comp`, `IntervalIntegrable.add`, `IntervalIntegrable.sub`, `intervalIntegrable_const`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_zero`
- Mathlib.Order (30): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `csInf_le`, `csSup_le`, `le_antisymm`, `le_ciSup`, `le_csInf`, `le_csSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_max_of_lt_right`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (31): `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `UniformContinuous.add`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `continuous_iff_continuousAt`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_univ`, `tendstoUniformly_congr`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 388 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
