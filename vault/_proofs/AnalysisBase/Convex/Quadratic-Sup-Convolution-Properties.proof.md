---
note: "Quadratic-Sup-Convolution-Properties"
lean_digest: "sha256:a13c711413b7f131e199316074bacea1b836b01e7c6282c953493c7f6036b172"
---

<!-- generated:start -->
# Proof of Properties of the quadratic sup-convolution

The record of the Lean proof of [[Quadratic-Sup-Convolution-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.quadraticSupConvolution_bounds`, in `AnalysisBase.Convex.QuadraticSupConvolution`
- `AnalysisBase.Convex.convexOn_quadraticSupConvolution_add_sq`, in `AnalysisBase.Convex.QuadraticSupConvolution`
- `AnalysisBase.Convex.quadraticSupConvolution_isSupergradient_norm_le_and_shift`, in `AnalysisBase.Convex.QuadraticSupConvolutionDifferentials`
- `AnalysisBase.Convex.quadraticInfConvolution_eq_neg_quadraticSupConvolution`, in `AnalysisBase.Convex.QuadraticSupConvolution`

## Prerequisites

### Used in the statement

- [[Frechet-Supergradient]]
- [[Mathlib-Convex-On]]
- [[Quadratic-Sup-Convolution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (61): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.sInf_def`, `Right.add_pos_of_nonneg_of_pos`, `Set.mem_neg`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_le_add`, `add_mul`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `conj_trivial`, `div_eq_inv_mul`, `div_le_iff₀`, `div_one`, `even_two_mul`, `le_div_iff₀`, `lt_div_iff₀`, `map_neg`, `map_sub`, `map_zero`, `max_sub_sub_right`, `mul_div_assoc'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_apply`, `smul_eq_mul`, `smul_neg`, `smul_smul`, `sq_lt_sq'`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_self`, `sub_sub`, `sub_zero`, `two_mul`, `zero_div`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (30): `Asymptotics.IsLittleO.def`, `Asymptotics.isLittleO_iff`, `Continuous.norm`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_smul`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasFDerivAtFilter.add_const`, `HasGradientAtFilter.eq_1`, `IsLocalMax.hasFDerivAt_eq_zero`, `LinearIsometryEquiv.injective`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `convex_univ`, `dist_eq_norm`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasGradientAt_iff_isLittleO_nhds_zero`, `inner_add_right`, `inner_smul_left`, `inner_smul_right`, `inner_zero_right`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_sub_sq_real`, `norm_zero`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_range`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `ciSup_le`, `iInf.eq_1`, `iSup.eq_1`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `max_le`, `max_self`
- Mathlib.Topology (17): `Continuous.comp'`, `Continuous.div_const`, `Continuous.fun_neg`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.upperSemicontinuous`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `Filter.Tendsto.add`, `Metric.mem_closedBall_self`, `UpperSemicontinuous.add`, `UpperSemicontinuous.upperSemicontinuousOn`, `UpperSemicontinuousOn.exists_isMaxOn`, `continuous_const`, `continuous_id'`, `tendsto_const_nhds`

The proof also uses 427 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
