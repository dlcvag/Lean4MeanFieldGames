---
note: "Hopf-Lax-Viscosity-Solution"
lean_digest: "sha256:82600a615233d8939a3e1c35c4a10193087648994c15e9413855c5cb8f04af3f"
---

<!-- generated:start -->
# Proof of The Hopf–Lax formula gives the viscosity solution, for Lipschitz initial data

The record of the Lean proof of [[Hopf-Lax-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySolution_eq_hopfLax_of_lipschitz`, in `PDEBase.HamiltonJacobi.HopfLaxViscosity`
- `PDEBase.HamiltonJacobi.hopfLax_isViscositySolution`, in `PDEBase.HamiltonJacobi.HopfLaxViscosity`
- `PDEBase.HamiltonJacobi.hopfLax_isViscositySolution_of_lagrangian`, in `PDEBase.HamiltonJacobi.HopfLaxViscosity`
- `PDEBase.HamiltonJacobi.hopfLax_isViscositySubsolution`, in `PDEBase.HamiltonJacobi.HopfLaxViscosity`
- `PDEBase.HamiltonJacobi.hopfLax_isViscositySupersolution`, in `PDEBase.HamiltonJacobi.HopfLaxViscosity`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Biconjugate]]
- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Conjugate-Convex]]
- [[Hopf-Lax-Minimizer-Exists]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (63): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_le`, `abs_zero`, `add_pos'`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_eq_inv_mul`, `div_le_one`, `div_mul_cancel₀`, `div_one`, `div_pos`, `half_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_left`, `lt_add_of_pos_right`, `map_add`, `map_neg`, `mul_assoc`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_le_abs`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_add`, `smul_eq_mul`, `smul_smul`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_sub_cancel`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (38): `Asymptotics.isLittleO_iff`, `ContDiff.differentiable`, `ConvexOn.continuousOn`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.continuousAt`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.isLittleO`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.dist_map`, `LinearIsometryEquiv.norm_map`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope`, `inner_neg_right`, `inner_smul_right`, `inner_zero_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (14): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.toReal_coe`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`, `Set.subset_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (42): `Eq.ge`, `Equiv.iSup_comp`, `Filter.Eventually.filter_mono`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `ciInf_le`, `exists_lt_of_ciInf_lt`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_ciInf`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_total`, `lt_max_of_lt_left`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_le_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (42): `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.fun_const_smul`, `Continuous.fun_sub`, `Continuous.lowerSemicontinuous`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.mono`, `Filter.Tendsto.neg`, `Iio_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.eventually_nhds_iff`, `Metric.mem_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_univ`, `continuous_add`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_id'`, `dist_self`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto`, `nhdsWithin_le_nhds`, `nhdsWithin_mono`, `self_mem_nhdsWithin`

The proof also uses 552 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
