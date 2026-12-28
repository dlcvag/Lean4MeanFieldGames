---
note: "Front-Propagation-Constant-Speed"
lean_digest: "sha256:1e4aeb666fe0d6152c28a6b3839a4fe4b05f75d97c0a3d2fed43c16fdfa43fc3"
---

<!-- generated:start -->
# Proof of Front propagation at constant speed: the solution is a minimum over a ball

The record of the Lean proof of [[Front-Propagation-Constant-Speed]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.frontPropagation_ball_isViscositySolution`, in `PDEBase.HamiltonJacobi.FrontPropagation`
- `PDEBase.HamiltonJacobi.frontPropagation_ball_unique`, in `PDEBase.HamiltonJacobi.FrontPropagation`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Viscosity-Uniqueness-Cauchy]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (61): `abs_le`, `abs_lt`, `abs_mul`, `abs_neg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_le_add`, `add_neg_cancel_comm_assoc`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_lt_one`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_pos`, `le_div_iff₀`, `lt_div_iff₀`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `nonpos_of_mul_nonpos_right`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_smul`, `sub_zero`, `zero_add`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (30): `Asymptotics.IsLittleO.bound`, `ContDiff.differentiable`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `Prod.norm_def`, `Real.norm_eq_abs`, `abs_norm_sub_norm_le`, `dist_eq_norm`, `dist_zero_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `norm_add_le`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_zero`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.image_mono`, `Set.image_singleton`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (29): `Eq.le`, `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Ici_self`, `Set.sdiff_singleton_eq_self`, `csInf_le`, `csInf_singleton`, `le_antisymm`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_le`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `subset_rfl`
- Mathlib.Topology (28): `Bornology.IsBounded.subset`, `Continuous.continuousOn`, `Ioo_mem_nhdsGT`, `IsCompact.exists_isMinOn`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.closedBall_zero`, `Metric.eventually_nhds_iff`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.continuous`, `UniformContinuousOn.mono`, `dist_comm`, `dist_triangle`, `ge_of_tendsto`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `self_mem_nhdsWithin`

The proof also uses 464 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
