---
note: "Transport-Positivity-Preservation"
lean_digest: "sha256:52db403d8381ae48fb593e3c117d08c5da1efcd1c35d43b1a92755cebebdb9f4"
---

<!-- generated:start -->
# Proof of Positivity preservation for the transport equation on the torus

The record of the Lean proof of [[Transport-Positivity-Preservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.transport_nonneg`, in `PDEBase.FokkerPlanck.ClassicalBasics`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.sum_congr`, `Finset.sum_mul`, `Int.floor_le`, `Int.lt_floor_add_one`, `add_apply`, `add_zero`, `div_nonpos_of_nonneg_of_nonpos`, `le_of_mul_le_mul_left`, `mul_neg_of_pos_of_neg`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_le_of_abs_le`, `neg_neg_of_pos`, `nonpos_of_mul_nonpos_right`, `one_mul`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `zero_apply`
- Mathlib.Analysis (41): `ContDiff.comp`, `ContDiff.comp_contDiffOn`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.const_mul`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `Real.continuous_exp`, `Real.exp_pos`, `Real.exp_zero`, `UniqueDiffOn.prod`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (4): `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.Tendsto.mono_left`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.mem_Icc`, `le_max_left`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `ne_of_lt`
- Mathlib.Topology (19): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_snd`, `inter_mem_nhdsWithin`, `isCompact_univ_pi`, `le_of_tendsto`, `nhdsWithin_le_iff`

The proof also uses 304 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
