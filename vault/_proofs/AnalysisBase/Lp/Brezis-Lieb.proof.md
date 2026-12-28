---
note: "Brezis-Lieb"
lean_digest: "sha256:3517e10437f5aff76b85ce1e2e750ee045f5b08bb271f89a01a5067ddf3a06e0"
---

<!-- generated:start -->
# Proof of The Brezis–Lieb lemma

The record of the Lean proof of [[Brezis-Lieb]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.brezisLieb`, in `AnalysisBase.Lp.AeLimits`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_le`, `abs_sub_le_iff`, `abs_zero`, `add_le_add`, `add_neg_cancel_right`, `add_pos'`, `add_sub_cancel`, `add_zero`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `inv_mul_cancel₀`, `inv_one`, `inv_pos_of_pos`, `le_abs_self`, `le_inv_mul_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_add_cancel`, `sub_self`, `sub_zero`, `two_mul`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (16): `ContinuousAt.rpow_const`, `Filter.Tendsto.rpow_const`, `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `convexOn_rpow`, `dist_zero_right`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (8): `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (25): `MeasureTheory.AEStronglyMeasurable.const_mul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.AEStronglyMeasurable.sup`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.sub`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_sub_le`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.mem_Ici`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`, `lt_trans`, `max_le`, `max_self`, `ne_of_gt`
- Mathlib.Topology (16): `ContinuousAt.add`, `ContinuousAt.inv₀`, `ContinuousAt.mul`, `ContinuousAt.sub`, `Filter.Tendsto.abs`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.max`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `Metric.continuousAt_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `continuousAt_const`, `continuousAt_id`, `squeeze_zero`, `tendsto_const_nhds`

The proof also uses 340 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
