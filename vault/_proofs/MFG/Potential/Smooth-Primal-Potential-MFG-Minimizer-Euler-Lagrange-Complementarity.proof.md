---
note: "Smooth-Primal-Potential-MFG-Minimizer-Euler-Lagrange-Complementarity"
lean_digest: "sha256:65f16c805f710788b2704c29a31c85cdbc6cb1a6378374e4fefce4deb2ccd923"
---

<!-- generated:start -->
# Proof of Smooth primal potential-MFG minimizer Euler-Lagrange complementarity

The record of the Lean proof of [[Smooth-Primal-Potential-MFG-Minimizer-Euler-Lagrange-Complementarity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.cylinder_smooth_primal_minimizer_euler_lagrange`, in `MFG.Potential.ClassicalOptimality`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Cylinder-Test-Spatial-Gradient]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Subgradient-Field-Gradient]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (54): `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_ite_eq'`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Nat.floor_le`, `Nat.le_ceil`, `Nat.sub_one_lt_floor`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_nonneg`, `add_zero`, `conj_trivial`, `div_le_iff₀`, `div_lt_div_iff_of_pos_right`, `div_one`, `inv_inv`, `inv_pos_of_pos`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_add_rev`, `neg_eq_zero`, `neg_le_abs`, `neg_le_neg`, `neg_one_mul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (39): `ConcaveOn.sub_strictConvexOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Continuous.clm_apply`, `Continuous.norm`, `ConvexOn.le_slope_of_hasDerivWithinAt`, `ConvexOn.slope_le_of_hasDerivWithinAt`, `Differentiable.continuous`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.hasDerivAt`, `IsLocalMin.hasDerivAt_eq_zero`, `PiLp.single_apply`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `StrictConcaveOn.eq_of_isMaxOn`, `StrictConvexOn.convexOn`, `StrictMonoOn.strictConvexOn_of_deriv`, `abs_real_inner_le_norm`, `convex_Ici`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope_zero`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasDerivAt_neg`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `real_inner_smul_left`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (10): `EReal.coe_le_coe_iff`, `EReal.sub_top`, `EReal.toReal_coe`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Rat.cast_add`, `Rat.cast_div`, `Rat.cast_natCast`, `Rat.cast_one`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (44): `Continuous.measurable`, `ContinuousLinearMap.memLp_of_bilin`, `Finset.measurable_fun_sum`, `Measurable.add`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.ereal_toReal`, `Measurable.iSup`, `Measurable.indicator`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.neg`, `Measurable.of_eval`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEquiv.measurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.add`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.const_smul`, `MeasureTheory.StronglyMeasurable.inner`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `MeasureTheory.ae_all_iff`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_lt_top_iff_isBoundedUnder`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_neg`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.stronglyMeasurable_const`, `aestronglyMeasurable_of_tendsto_ae`, `measurable_const`, `measurable_of_tendsto_metrizable`, `measurable_subtype_coe`
- Mathlib.Order (29): `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `Set.Icc_subset_Ici_self`, `Set.mem_Ici`, `Set.mem_compl_singleton_iff`, `eq_or_lt_of_le`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_iSup_of_le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_irrefl`, `lt_of_not_ge`, `lt_trichotomy`, `ne_of_gt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (29): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.mono`, `ContinuousWithinAt.tendsto`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `Icc_mem_nhds`, `Ici_mem_nhds`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsMinOn.isLocalMin`, `Monotone.continuous_of_surjective`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_id`, `continuous_subtype_val`, `interior_Ici`, `intermediate_value_Icc`, `isCompact_univ_pi`, `le_of_tendsto`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhdsWithin_iff`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_pi_nhds`

The proof also uses 524 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
