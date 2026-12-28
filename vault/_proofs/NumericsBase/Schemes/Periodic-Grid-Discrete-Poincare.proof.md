---
note: "Periodic-Grid-Discrete-Poincare"
lean_digest: "sha256:e22c9aa0e14ddad3d1d81849a4f95aed7f61c46b96b241442dc925015d42e7b6"
---

<!-- generated:start -->
# Proof of Discrete Poincaré inequality on the periodic grid

The record of the Lean proof of [[Periodic-Grid-Discrete-Poincare]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.periodicGridInner_forwardDiff_poincare`, in `NumericsBase.Schemes.PeriodicGridPoincare`

## Prerequisites

### Used in the statement

- [[Periodic-Grid-Difference-Operators]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (62): `CharP.cast_eq_zero`, `Equiv.sum_comp`, `Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_eq_single`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Nat.cast_ne_zero`, `NeZero.pos`, `RingHomCompTriple.comp_apply`, `div_le_div_iff_of_pos_right`, `div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `div_le_self`, `div_nonneg`, `div_one`, `div_pos`, `eq_of_mul_inv_eq_one`, `geom_sum_mul`, `inv_one`, `inv_pow`, `le_of_mul_le_mul_left`, `map_add`, `map_mul`, `map_one`, `map_pow`, `map_sum`, `mul_comm`, `mul_div_cancel₀`, `mul_eq_zero`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_left_cancel₀`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pow`, `mul_right_cancel₀`, `neg_eq_zero`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_add`, `pow_le_pow_left₀`, `pow_mul`, `pow_ne_zero`, `pow_succ`, `pow_zero`, `sq`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_ne_zero`, `sub_self`, `zero_div`, `zero_pow`
- Mathlib.Analysis (20): `Complex.exp_eq_one_iff`, `Complex.exp_mul_I`, `Complex.exp_nat_mul`, `Complex.exp_ne_zero`, `Complex.exp_two_pi_mul_I`, `Complex.inv_eq_conj`, `Complex.normSq_eq_norm_sq`, `Complex.norm_exp_ofReal_mul_I`, `Complex.ofReal_cos`, `Complex.ofReal_sin`, `Real.cos_sq'`, `Real.cos_sq_add_sin_sq`, `Real.cos_two_mul`, `Real.pi_pos`, `Real.sin_nonneg_of_nonneg_of_le_pi`, `Real.sin_pi_sub`, `Real.sin_zero`, `Real.strictMonoOn_sin`, `norm_mul`, `norm_zero`
- Mathlib.Basic (12): `Complex.conj_ofReal`, `Complex.mul_conj`, `Complex.normSq_add_mul_I`, `Complex.ofReal_div`, `Complex.ofReal_mul`, `Complex.ofReal_natCast`, `Complex.ofReal_pow`, `Complex.ofReal_re`, `Complex.ofReal_sub`, `Complex.ofReal_sum`, `Complex.re_sum`, `eq_or_ne`
- Mathlib.Data (6): `Fin.sum_univ_eq_sum_range`, `Fintype.card_fin`, `Int.cast_natCast`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.Order (11): `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `StrictMonoOn.monotoneOn`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `ne_of_gt`

The proof also uses 506 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
