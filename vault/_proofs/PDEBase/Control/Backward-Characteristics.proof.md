---
note: "Backward-Characteristics"
lean_digest: "sha256:95a8ee7b1679a3c030336233f04a116f479675425e89b96c6393c5cc26e4d87c"
---

<!-- generated:start -->
# Proof of Backward characteristics of a solution of the cell problem

The record of the Lean proof of [[Backward-Characteristics]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_backward_characteristic`, in `PDEBase.Control.BackwardCharacteristics`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Cauchy-Value-Function]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Lax-Oleinik-Semigroup]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]
- [[Periodic-Coercive-Hamiltonian]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Lax-Oleinik-Cell-Solution]]
- [[Periodic-Action-Minimizer-Regularity]]
- [[Lax-Oleinik-Minimizer]]
- [[Cauchy-Value-DPP]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (60): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Nat.ceil_le`, `Nat.floor_eq_iff`, `Nat.floor_natCast`, `Nat.le_ceil`, `Nat.one_le_ceil_iff`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_assoc`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `inv_pos_of_pos`, `le_div_iff₀`, `map_neg`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_nonpos`, `neg_zero`, `one_le_two`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (101): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.of_le`, `ContDiffWithinAt.differentiableWithinAt`, `ContDiffWithinAt.mono_of_mem_nhdsWithin`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.differentiableAt`, `HasDerivAt.comp_add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.derivWithin`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_ofNat`, `contDiffOn_const`, `contDiffOn_id`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `differentiable_const`, `differentiable_id`, `dist_zero_right`, `enorm_ne_top`, `fderiv_fun_const`, `fderiv_sub_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_right`, `inner_add_left`, `inner_gradient_left`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`, `uniqueDiffOn_Icc`, `uniqueDiffOn_Iic`
- Mathlib.Basic (9): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`, `ExistsUnique.exists`, `ExistsUnique.unique`, `Real.le_coe_toNNReal`
- Mathlib.Data (7): `Nat.cast_add`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_sub`, `Nat.cast_zero`, `Set.mem_univ`, `one_add_one_eq_two`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (46): `Continuous.comp_aestronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.congr`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.symm`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_union`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `Real.volume_Ioc`, `aestronglyMeasurable_union_iff`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_same`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `measurableSet_Ioc`
- Mathlib.Order (40): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_subset_Icc`, `Set.Iio_subset_Iic_self`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_union_Ioc_eq_Ioc`, `Set.Ioo_subset_Icc_self`, `Set.mem_Iic`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciSup_le`, `csInf_le`, `eq_or_lt_of_le`, `iSup_congr`, `le_antisymm`, `le_ciSup`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_top`, `lt_of_le_of_ne`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (28): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `Metric.mem_closedBall_self`, `OpenPartialHomeomorph.right_inv`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_Iio`, `isOpen_Ioo`, `mem_nhdsWithin`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 680 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
