---
note: "SDE-Deterministic-Examples"
lean_digest: "sha256:b5dc262ce75c3cf7e198776863955efeedabbb09ca7605ffa093bc1fc0daa2ca"
---

<!-- generated:start -->
# Proof of Why the conditions of the existence and uniqueness theorem are needed

The record of the Lean proof of [[SDE-Deterministic-Examples]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.not_exists_abs_sq_le_mul_one_add_abs`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`
- `AnalysisBase.Stochastic.hasDerivAt_one_div_one_sub`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`
- `AnalysisBase.Stochastic.lt_one_and_eq_one_div_one_sub`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`
- `AnalysisBase.Stochastic.not_exists_abs_rpow_two_thirds_sub_le`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`
- `AnalysisBase.Stochastic.hasDerivAt_ite_sub_pow_three`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`
- `AnalysisBase.Stochastic.injOn_ite_sub_pow_three`, in `AnalysisBase.Stochastic.SDEDeterministicExamples`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `abs_of_nonneg`, `abs_pow`, `abs_zero`, `add_zero`, `div_inv_eq_mul`, `div_one`, `div_pos`, `div_self`, `le_abs_self`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_self_nonneg`, `neg_div`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_zero`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`
- Mathlib.Analysis (20): `Asymptotics.isLittleO_iff`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.const_sub`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inv`, `HasDerivAt.pow`, `HasDerivAt.sub_const`, `HasDerivWithinAt.add`, `HasDerivWithinAt.inv`, `HasDerivWithinAt.neg`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_ofNat`, `Real.zero_rpow`, `constant_of_has_deriv_right_zero`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_isLittleO`, `hasDerivWithinAt_id`, `image_le_of_deriv_right_le_deriv_boundary`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (19): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ico_subset_Icc_self`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_or_ge`, `lt_trichotomy`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (8): `ContinuousOn.add`, `ContinuousOn.div`, `ContinuousOn.neg`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `Metric.eventually_nhds_iff`, `continuousOn_const`, `continuousOn_id`

The proof also uses 358 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
