---
note: "AG-Influx-Asymptotics"
lean_digest: "sha256:3ec9aae77d7083e1511f9258ae171d9e25ccb6096f136a8572533abb4cfc06c1"
---

<!-- generated:start -->
# Proof of Small-radius asymptotics of the influx (Lemma 3.1)

The record of the Lean proof of [[AG-Influx-Asymptotics]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.influx_smallRadius`, in `Papers.AshrafyanGomes2026.Headline`

## Prerequisites

### Used in the statement

- [[AG-Unit-Vector]]
- [[AG-Influx]]
- [[AG-Influx-Density]]
- [[AG-Local-Regularity]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `abs_add_le`, `abs_div`, `abs_max_sub_max_le_abs`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_le_add`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_one`, `div_pos`, `map_sub`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_max_of_nonneg`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_abs_le`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_one`, `pow_pos`, `sub_zero`, `zero_add`
- Mathlib.Analysis (33): `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderiv_of_isOpen`, `ContDiffOn.differentiableOn`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.differentiableAt`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.sub`, `IsCompact.exists_bound_of_continuousOn`, `Prod.norm_def`, `Real.abs_cos_le_one`, `Real.abs_sin_le_one`, `Real.continuousAt_rpow_const`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `convex_closedBall`, `dist_eq_norm`, `norm_fst_le`, `norm_nonneg`, `norm_smul`, `norm_snd_le`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (2): `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.singleton_subset_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (4): `Continuous.intervalIntegrable`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (17): `Eq.trans_le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_not_ge`, `max_le`, `ne_of_gt`
- Mathlib.Topology (37): `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_smul`, `Continuous.fst`, `Continuous.max`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousAt.tendsto`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `Filter.Tendsto.const_mul`, `HolderOnWith.dist_le`, `Ioo_mem_nhdsGT`, `IsCompact.cthickening`, `IsOpen.mem_nhds`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.dist_le_mul`, `Metric.closedBall_subset_ball`, `Metric.closedBall_subset_closedBall`, `Metric.closedBall_subset_cthickening`, `Metric.cthickening_singleton`, `Metric.isOpen_iff`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Real.dist_eq`, `continuous_add`, `continuous_const`, `continuous_id'`, `continuous_mul`, `dist_nonneg`, `isCompact_singleton`, `nhdsWithin_le_nhds`, `squeeze_zero'`

The proof also uses 358 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
