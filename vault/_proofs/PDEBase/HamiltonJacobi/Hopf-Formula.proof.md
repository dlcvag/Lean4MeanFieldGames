---
note: "Hopf-Formula"
lean_digest: "sha256:1e1a274b4b055f171907261ae563e742df3e22986bd33162a6ac69c6e46bd9e6"
---

<!-- generated:start -->
# Proof of The Hopf formula for convex Lipschitz initial data

The record of the Lean proof of [[Hopf-Formula]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopf_formula`, in `PDEBase.HamiltonJacobi.HopfFormula`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Subgradient-At-Continuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (91): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `OfNat.ofNat_ne_zero`, `Prod.fst_sum`, `Prod.snd_sum`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_cases`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_sub_abs_le_abs_sub`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_neg_add_add_cancel`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_one_of_le₀`, `div_lt_iff₀`, `div_one`, `div_pos`, `even_two_mul`, `inv_mul_le_iff₀`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_div_iff₀`, `le_mul_of_one_le_right`, `le_of_mul_le_mul_left`, `le_sub_comm`, `map_add`, `map_sub`, `map_zero`, `mul_comm`, `mul_div_assoc`, `mul_div_assoc'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_abs_le`, `neg_add_cancel`, `neg_add_rev`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_apply_eq_self`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_div`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (93): `ContDiff.add`, `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.exp`, `ContDiff.mul`, `ContDiff.pow`, `ContDiff.sub`, `Continuous.inner`, `Continuous.norm`, `Continuous.rexp`, `ContinuousLinearMap.hasFDerivAt`, `Convex.closure`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.const_sub`, `HasDerivAt.div_const`, `HasDerivAt.exp`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.pow`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivAt.tendsto_slope_zero`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.congr_of_eventuallyEq`, `HasFDerivAt.const_add`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.mul`, `HasFDerivAt.mul_const`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `InnerProductSpace.toDual_symm_apply`, `IsLocalMax.hasFDerivAt_eq_zero`, `LinearIsometryEquiv.symm_apply_eq`, `PiLp.ext`, `Real.add_one_le_exp`, `Real.exp_add`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.norm_ofNat`, `Real.one_le_exp`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_norm_sq`, `contDiff_snd`, `convex_convexHull`, `dist_eq_norm`, `dist_zero_right`, `eq_pos_convex_span_of_mem_convexHull`, `geometric_hahn_banach_point_closed`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_snd`, `inner_add_left`, `inner_neg_left`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sum`, `inner_zero_left`, `inner_zero_right`, `mem_closedBall_zero_iff`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `subset_convexHull`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (11): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.Nonempty.to_subtype`, `Set.ext`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (51): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_right`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `LT.lt.trans_le'`, `StrictMono.tendsto_atTop`, `ciInf_le`, `ciSup_le`, `exists_lt_of_lt_ciSup`, `inf_of_le_left`, `inf_of_le_right`, `isMaxOn_iff`, `isMinOn_iff`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_left`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `sup_of_le_left`, `sup_of_le_right`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (52): `Continuous.add_const`, `Continuous.comp'`, `Continuous.const_add`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.tendsto`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.sub_comp`, `Filter.Tendsto.add`, `Filter.Tendsto.inv_tendsto_atTop`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.smul_const`, `IsCompact.exists_isMaxOn`, `IsCompact.tendsto_subseq`, `IsLocalMaxOn.isLocalMax`, `IsLocalMinOn.isLocalMin`, `IsMaxOn.isLocalMaxOn`, `IsMinOn.isLocalMinOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.dist_le_mul`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `Metric.continuousAt_iff`, `Metric.mem_closure_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_add`, `continuous_const`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_mul`, `dist_nonneg`, `isClosed_closure`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `le_of_tendsto_of_tendsto'`, `self_mem_nhdsWithin`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`

The proof also uses 619 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
