---
note: "Fokker-Planck-Positivity-Preservation"
lean_digest: "sha256:5d5913a8a8f3ab59ab9f6e97f8c62a3bad1828915d1039c63b43754a741b20ea"
---

<!-- generated:start -->
# Proof of Positivity preservation for the Fokker–Planck equation on the torus

The record of the Lean proof of [[Fokker-Planck-Positivity-Preservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_nonneg`, in `PDEBase.FokkerPlanck.ClassicalBasics`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_nonneg`, `Int.floor_le`, `Int.lt_floor_add_one`, `abs_lt`, `add_apply`, `add_zero`, `div_nonpos_of_nonneg_of_nonpos`, `div_pos`, `le_of_mul_le_mul_left`, `mul_neg_of_pos_of_neg`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_le_of_abs_le`, `neg_neg_of_pos`, `nonpos_of_mul_nonpos_right`, `one_mul`, `one_smul`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_zero`, `zero_apply`, `zero_smul`
- Mathlib.Analysis (54): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.comp_contDiffOn`, `ContDiff.contDiffOn`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.mul`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `Real.continuous_exp`, `Real.exp_pos`, `Real.exp_zero`, `UniqueDiffOn.prod`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `convex_Ico`, `convex_Ioo`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `strictAntiOn_of_deriv_neg`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (4): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (17): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.mem_Icc`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `ne_of_lt`
- Mathlib.Topology (29): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.smul`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `Metric.eventually_nhds_iff`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_id`, `continuous_snd`, `inter_mem_nhdsWithin`, `interior_Ico`, `interior_Ioo`, `isCompact_univ_pi`, `le_of_tendsto`, `nhdsWithin_le_iff`

The proof also uses 370 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
