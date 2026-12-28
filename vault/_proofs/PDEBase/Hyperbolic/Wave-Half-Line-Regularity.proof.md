---
note: "Wave-Half-Line-Regularity"
lean_digest: "sha256:cfb5b8a84a83a298d2f61d4a49c525e5cd5a8c656b4381a8c53c59168342239b"
---

<!-- generated:start -->
# Proof of Regularity of the half-line wave reflection formula

The record of the Lean proof of [[Wave-Half-Line-Regularity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveHalfLine_contDiffOn`, in `PDEBase.Hyperbolic.WaveHalfLine`

## Prerequisites

### Used in the statement

- [[Wave-Half-Line-Formula]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_zero`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_neg`, `neg_nonneg`, `neg_nonpos`, `neg_pos`, `neg_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`
- Mathlib.Analysis (37): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.div_const`, `ContDiff.sub`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `DifferentiableWithinAt.hasDerivWithinAt`, `Filter.Tendsto.norm`, `HasDerivAt.comp`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.neg`, `HasDerivWithinAt.comp`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.neg`, `HasDerivWithinAt.union`, `HasStrictDerivAt.hasDerivAt`, `contDiffOn_one_iff_derivWithin`, `contDiffOn_succ_iff_derivWithin`, `contDiff_fst`, `contDiff_one_iff_deriv`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `hasDerivAt_neg`, `hasDerivWithinAt_univ`, `norm_neg`, `norm_nonneg`, `norm_zero`, `tendsto_iff_norm_sub_tendsto_zero`, `uniqueDiffOn_Ici`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `Continuous.integral_hasStrictDerivAt`, `Continuous.intervalIntegrable`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_neg`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_neg`
- Mathlib.Order (12): `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ici_union_Iic`, `Set.mem_Ici`, `Set.uIcc_of_le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_trichotomy`
- Mathlib.Topology (14): `Continuous.continuousAt`, `Continuous.tendsto`, `ContinuousAt.comp`, `ContinuousAt.congr`, `ContinuousAt.eq_1`, `ContinuousAt.neg`, `ContinuousOn.comp_continuous`, `ContinuousOn.continuousAt`, `Ici_mem_nhds`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `continuous_abs`, `continuous_iff_continuousAt`, `squeeze_zero`

The proof also uses 266 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
