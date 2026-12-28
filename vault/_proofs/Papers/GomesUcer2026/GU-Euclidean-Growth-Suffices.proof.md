---
note: "GU-Euclidean-Growth-Suffices"
lean_digest: "sha256:1f0f5d062b2977a0f7749146ba742063800ca708ceacbefe7f352cf3efa8f07a"
---

<!-- generated:start -->
# Proof of The growth assumptions with the Euclidean norm suffice

The record of the Lean proof of [[GU-Euclidean-Growth-Suffices]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `TimeDependentMFGChallenge.Supplementary.exists_powerGrowth_of_euclidean`, in `Papers.GomesUcer2026.Supplementary`

## Prerequisites

### Used in the statement

- [[GU-Conjugate-Exponent]]
- [[GU-Unit-Cube]]
- [[GU-Cylinder]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[GU-Euclidean-Growth]]
- [[Mathlib-Integral]]
- [[GU-Power-Growth-Assumption]]
- [[GU-Highest-Order-Free]]
- [[GU-Joint-High-Order-Free]]
- [[GU-No-Density-High-Order]]
- [[GU-No-Time-Space-High-Order]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `Finset.prod_congr`, `Finset.prod_const_one`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_le_sum`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_nonneg`, `div_eq_mul_one_div`, `div_le_iff₀`, `div_le_one`, `div_nonneg`, `div_pos`, `div_self`, `le_mul_of_one_le_left`, `le_mul_of_one_le_right`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_div`, `neg_eq_zero`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div_le_one_div_of_le`, `one_le_div`, `one_le_mul_of_one_le_of_one_le`, `one_lt_div`, `pow_le_pow_left₀`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_pow`
- Mathlib.Analysis (19): `Real.abs_le_sqrt`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.one_le_rpow`, `Real.rpow_inv_rpow`, `Real.rpow_le_one_of_one_le_of_nonpos`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `Real.sqrt_le_iff`, `Real.sqrt_nonneg`, `Real.sqrt_zero`, `Real.zero_rpow`, `norm_le_pi_norm`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (7): `Finset.card_univ`, `Finset.mem_univ`, `Fintype.card_fin`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (12): `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MemLp.add`, `MeasureTheory.ae.congr_simp`, `MeasureTheory.ae_neBot`, `MeasureTheory.ae_zero`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.memLp_const`, `MeasureTheory.volume_pi_pi`, `Real.volume_Ico`, `Real.volume_Ioo`
- Mathlib.Order (18): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_not_ge`, `lt_trans`, `not_le`

The proof also uses 305 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
