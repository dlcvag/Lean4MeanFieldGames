---
note: "Approx-FDeriv-Unique"
lean_digest: "sha256:68544af42fe3615d0fdc721a04f353e2ab461ca4d28de384592a1b9022be8df6"
---

<!-- generated:start -->
# Proof of Uniqueness of the approximate Fréchet derivative

The record of the Lean proof of [[Approx-FDeriv-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.HasApproxFDerivAt.unique`, in `AnalysisBase.Lp.ApproximateDifferentiability`

## Prerequisites

### Used in the statement

- [[Has-Approx-FDeriv-At]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (30): `abs_of_pos`, `add_pos'`, `add_zero`, `div_pos`, `inv_mul_cancel₀`, `inv_ne_zero`, `inv_pos`, `le_div_iff₀`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_inv`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_zero`, `one_div`, `pow_nonneg`, `pow_pos`, `smul_ne_zero`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `zero_add`
- Mathlib.Analysis (9): `ContinuousLinearMap.le_opNorm`, `Real.norm_eq_abs`, `dist_eq_norm`, `finrank_euclideanSpace_fin`, `norm_add_le`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`
- Mathlib.Basic (5): `ENNReal.add_div`, `ENNReal.div_le_div`, `ENNReal.mul_div_cancel_right`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_pos`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_inter_iff`, `Set.mem_union`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (5): `MeasureTheory.Measure.addHaar_closedBall'`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`, `Metric.measure_closedBall_pos`
- Mathlib.Order (17): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`, `not_lt_of_ge`
- Mathlib.Topology (4): `ContinuousLinearMap.ext`, `Filter.Tendsto.add`, `ge_of_tendsto`, `self_mem_nhdsWithin`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
