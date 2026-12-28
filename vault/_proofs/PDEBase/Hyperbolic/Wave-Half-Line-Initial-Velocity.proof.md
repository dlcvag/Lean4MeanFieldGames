---
note: "Wave-Half-Line-Initial-Velocity"
lean_digest: "sha256:70ed936d64046df160311d9f25b18b6b4a9173cc4cd288123993c56bc3571388"
---

<!-- generated:start -->
# Proof of Initial velocity for the half-line wave formula

The record of the Lean proof of [[Wave-Half-Line-Initial-Velocity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveHalfLine_tendsto_deriv`, in `PDEBase.Hyperbolic.WaveHalfLine`

## Prerequisites

### Used in the statement

- [[Wave-Half-Line-Formula]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_zero`, `add_zero`, `mul_div_cancel_left₀`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_neg`, `neg_nonneg`, `neg_nonpos`, `neg_pos`, `neg_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `two_mul`, `zero_add`, `zero_div`
- Mathlib.Analysis (38): `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiffOn.continuousOn`, `DifferentiableAt.hasDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `Filter.EventuallyEq.deriv_eq`, `Filter.Tendsto.norm`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.comp_const_add`, `HasDerivAt.comp_const_sub`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.div_const`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasDerivWithinAt.comp`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.neg`, `HasDerivWithinAt.union`, `HasStrictDerivAt.hasDerivAt`, `contDiffOn_one_iff_derivWithin`, `contDiffOn_succ_iff_derivWithin`, `contDiff_one_iff_deriv`, `contDiff_succ_iff_deriv`, `hasDerivAt_neg`, `hasDerivWithinAt_univ`, `norm_neg`, `norm_nonneg`, `norm_zero`, `tendsto_iff_norm_sub_tendsto_zero`, `uniqueDiffOn_Ici`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `Continuous.integral_hasStrictDerivAt`, `Continuous.intervalIntegrable`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_neg`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_neg`
- Mathlib.Order (14): `Filter.EventuallyEq.symm`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ici_union_Iic`, `Set.mem_Ici`, `Set.uIcc_of_le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_trichotomy`
- Mathlib.Topology (25): `Continuous.comp'`, `Continuous.continuousAt`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.tendsto`, `ContinuousAt.comp`, `ContinuousAt.congr`, `ContinuousAt.eq_1`, `ContinuousAt.neg`, `ContinuousOn.comp_continuous`, `ContinuousOn.continuousAt`, `Ici_mem_nhds`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `continuous_abs`, `continuous_add`, `continuous_id'`, `continuous_iff_continuousAt`, `nhdsWithin_le_nhds`, `nhdsWithin_mono`, `self_mem_nhdsWithin`, `squeeze_zero`

The proof also uses 297 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
