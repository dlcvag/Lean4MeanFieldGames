---
note: "Lax-Oleinik-Minimizer"
lean_digest: "sha256:37a8d9d2fe4c444a684f92289415d84b917af2158d75df3b438e9bdf0f197f8f"
---

<!-- generated:start -->
# Proof of Existence and regularity of a minimizer of the Lax–Oleinik semigroup

The record of the Lean proof of [[Lax-Oleinik-Minimizer]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_laxOleinikSemigroup_minimizer`, in `PDEBase.Control.BackwardCharacteristics`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]
- [[Lax-Oleinik-Semigroup]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Lagrangian-Gradients]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Tonelli-Legendre-Hamiltonian]]

## Theorems used in the proof

- [[Periodic-Action-Minimizer-Initial-Cost]]
- [[Periodic-Action-Minimizer-Regularity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_nonneg`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `inv_pos_of_pos`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (50): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffOn.congr`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_ofNat`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `derivWithin_congr`, `differentiable_id`, `enorm_ne_top`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `norm_nonneg`
- Mathlib.Basic (6): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (31): `Continuous.comp_aestronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.congr`, `IntervalIntegrable.mono_set`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_const`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `Real.volume_Ioc`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_same`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `measurableSet_Ioc`
- Mathlib.Order (18): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `csInf_le`, `le_antisymm`, `le_csInf`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (11): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousOn.add`, `ContinuousOn.mono`, `IsCompact.image`, `LipschitzWith.continuous`, `continuousOn_const`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 514 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
