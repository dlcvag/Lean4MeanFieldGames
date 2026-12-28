---
note: "Approx-FDeriv-Zero-Of-Eq-Zero-AE"
lean_digest: "sha256:9644d932b1fcc266de03bcdb21f77a35b67e6f78ff39dcbd857e0c506a6502c9"
---

<!-- generated:start -->
# Proof of Any approximate derivative vanishes almost everywhere on the zero set

The record of the Lean proof of [[Approx-FDeriv-Zero-Of-Eq-Zero-AE]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.ae_eq_zero_of_hasApproxFDerivAt`, in `AnalysisBase.Lp.ApproximateDifferentiability`

## Prerequisites

### Used in the statement

- [[Has-Approx-FDeriv-At]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Set.mem_add`, `Set.mem_smul_set`, `abs_of_pos`, `add_pos'`, `add_zero`, `div_pos`, `inv_mul_cancel₀`, `inv_ne_zero`, `inv_pos`, `le_div_iff₀`, `map_sub`, `map_zero`, `mul_assoc`, `mul_inv`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_zero`, `one_div`, `smul_ne_zero`, `smul_sub`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`, `zero_sub`
- Mathlib.Analysis (9): `ContinuousLinearMap.le_opNorm`, `Real.norm_eq_abs`, `dist_eq_norm`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`
- Mathlib.Basic (1): `ENNReal.div_le_div_right`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_comm`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (13): `Besicovitch.ae_tendsto_measure_inter_div`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.tendsto_addHaar_inter_smul_one_of_density_one`, `MeasureTheory.Measure.tendsto_addHaar_inter_smul_zero_of_density_zero`, `MeasureTheory.ae_iff`, `MeasureTheory.measurableSet_toMeasurable`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_toMeasurable`, `MeasureTheory.subset_toMeasurable`, `Metric.measure_closedBall_pos`, `measurableSet_closedBall`
- Mathlib.Order (13): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (5): `ContinuousLinearMap.ext`, `Metric.mem_closedBall`, `dist_add_left`, `le_of_tendsto_of_tendsto`, `self_mem_nhdsWithin`

The proof also uses 335 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
