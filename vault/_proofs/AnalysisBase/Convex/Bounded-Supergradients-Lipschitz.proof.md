---
note: "Bounded-Supergradients-Lipschitz"
lean_digest: "sha256:7030435aeedb327d67734ac23961d040846a380eaec3420556317254907c87df"
---

<!-- generated:start -->
# Proof of Bounded supergradients imply a Lipschitz bound

The record of the Lean proof of [[Bounded-Supergradients-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le`, in `AnalysisBase.Convex.SupergradientLipschitz`

## Prerequisites

### Used in the statement

- [[Frechet-Supergradient]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_of_pos`, `add_apply`, `add_pos'`, `add_zero`, `conj_trivial`, `div_eq_mul_inv`, `div_le_div_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `lt_div_iff₀`, `map_sub`, `mul_div_assoc`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_mul_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_apply`, `sq_nonneg`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `two_mul`, `two_ne_zero`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (35): `Asymptotics.IsLittleO.def`, `Continuous.norm`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.sub`, `HasFDerivAt.add`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `HasGradientAtFilter.eq_1`, `Real.continuous_sqrt`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_iff`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `dist_eq_norm`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_inv`, `hasFDerivAt_id`, `hasGradientAt_iff_isLittleO_nhds_zero`, `inner_smul_left`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (25): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (35): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.pow`, `Continuous.sub`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.div`, `ContinuousOn.mul`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.div`, `Filter.Tendsto.pow`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsOpen.mem_nhds`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.continuousAt_iff`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`

The proof also uses 440 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
