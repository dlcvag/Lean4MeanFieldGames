---
note: "Wave-Uniqueness-Interval"
lean_digest: "sha256:b97233a99d8b4cb8d67d41c7faa03a53e38028b8d51fbe0f3ee28db8dcd8a4fd"
---

<!-- generated:start -->
# Proof of Uniqueness for the one-dimensional wave equation on a bounded interval

The record of the Lean proof of [[Wave-Uniqueness-Interval]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.wave_unique_interval`, in `PDEBase.Hyperbolic.WaveEnergy`

## Prerequisites

### Used in the statement

- [[Wave-Space-Time-Partial-Derivatives]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `add_nonneg`, `add_zero`, `map_add`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `one_mul`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_pow`
- Mathlib.Analysis (32): `ContDiffOn.clm_apply`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderivWithin`, `ContDiffOn.sub`, `ContDiffWithinAt.isSymmSndFDerivWithinAt`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.add`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.mul`, `HasDerivAt.pow`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.prodMk`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsSymmSndFDerivWithinAt.eq`, `UniqueDiffOn.prod`, `contDiffOn_const`, `differentiableWithinAt_const`, `fderivWithin_clm_apply`, `fderivWithin_congr'`, `fderivWithin_fun_const`, `fderivWithin_fun_sub`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `minSmoothness_of_isRCLikeNormedField`, `uniqueDiffOn_Icc`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (12): `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.integral_integral_swap`, `intervalIntegrable_const`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`
- Mathlib.Order (12): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `Set.Icc_prod_Icc`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `le_refl`, `le_rfl`, `lt_of_le_of_ne`
- Mathlib.Topology (20): `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.const_mul`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.pow`, `Icc_mem_nhds`, `IsCompact.prod`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_prod_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `interior_Icc`, `interior_prod_eq`

The proof also uses 343 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
