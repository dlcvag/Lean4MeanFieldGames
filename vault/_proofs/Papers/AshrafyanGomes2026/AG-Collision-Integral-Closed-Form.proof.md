---
note: "AG-Collision-Integral-Closed-Form"
lean_digest: "sha256:717896df0b19d7adeb16244603e188f6b398092bcf51e1e918392aa2265a23e4"
---

<!-- generated:start -->
# Proof of Closed form of the collision integral (Proposition 3.2)

The record of the Lean proof of [[AG-Collision-Integral-Closed-Form]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.collisionIntegral_closedForm`, in `Papers.AshrafyanGomes2026.Headline`

## Prerequisites

### Used in the statement

- [[AG-Unit-Vector]]
- [[AG-Collision-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Fin.sum_univ_two`, `Polynomial.C_add`, `Polynomial.C_mul`, `Polynomial.coeff_C`, `Polynomial.coeff_C_succ`, `Polynomial.coeff_X`, `Polynomial.coeff_X_pow`, `Polynomial.coeff_add`, `Polynomial.coeff_mul_C`, `Polynomial.coeff_mul_X`, `Polynomial.coeff_sub`, `Polynomial.mul_coeff_zero`, `abs_lt`, `abs_nonneg`, `add_zero`, `div_lt_iff₀`, `div_one`, `lt_div_iff₀`, `map_add`, `map_mul`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_add_rev`, `neg_div`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (24): `Complex.norm_def`, `Complex.norm_mul_cos_arg`, `Complex.norm_mul_sin_arg`, `Real.arccos_lt_pi`, `Real.arccos_neg`, `Real.arccos_pos`, `Real.continuous_cos`, `Real.cos_add_two_pi`, `Real.cos_arccos`, `Real.cos_le_cos_of_nonneg_of_le_pi`, `Real.cos_le_one`, `Real.cos_sub`, `Real.cos_two_mul'`, `Real.cos_two_pi_sub`, `Real.neg_one_le_cos`, `Real.sin_arccos`, `Real.sin_sq_add_cos_sq`, `Real.sin_two_mul`, `Real.sin_two_pi`, `Real.sin_two_pi_sub`, `Real.sin_zero`, `Real.sqrt_mul`, `Real.sqrt_sq`, `integral_cos`
- Mathlib.Basic (1): `Complex.normSq_apply`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (3): `Matrix.charpoly_fin_two`, `Matrix.det_fin_two`, `Matrix.trace_fin_two`
- Mathlib.MeasureTheory (11): `Continuous.intervalIntegrable`, `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_mul_sub`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_zero`
- Mathlib.Order (10): `LT.lt.le`, `Set.uIcc_of_le`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `ne_of_gt`
- Mathlib.Topology (5): `Continuous.const_add`, `Continuous.const_mul`, `Continuous.fun_neg`, `Continuous.sup`, `continuous_const`

The proof also uses 378 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
