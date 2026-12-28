---
note: "AG-Traceless-Collision-Integral"
lean_digest: "sha256:0f37ae811dcffd7b311e5ce97312cbf228e2b10adb51dcb6104dceeeeb951dd1"
---

<!-- generated:start -->
# Proof of Collision integral of a traceless matrix (Remark 3.3)

The record of the Lean proof of [[AG-Traceless-Collision-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.collisionIntegral_of_trace_eq_zero`, in `Papers.AshrafyanGomes2026.CollisionIntegral`

## Prerequisites

### Used in the statement

- [[AG-Unit-Vector]]
- [[AG-Collision-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Fin.sum_univ_two`, `OfNat.ofNat_ne_zero`, `abs_lt`, `abs_nonneg`, `abs_zero`, `add_zero`, `div_lt_iff₀`, `div_one`, `lt_div_iff₀`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_add_rev`, `neg_div`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_div`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (25): `Complex.norm_def`, `Complex.norm_mul_cos_arg`, `Complex.norm_mul_sin_arg`, `Real.arccos_lt_pi`, `Real.arccos_neg`, `Real.arccos_pos`, `Real.arccos_zero`, `Real.continuous_cos`, `Real.cos_add_two_pi`, `Real.cos_arccos`, `Real.cos_le_cos_of_nonneg_of_le_pi`, `Real.cos_sub`, `Real.cos_two_mul'`, `Real.cos_two_pi_sub`, `Real.neg_one_le_cos`, `Real.sin_arccos`, `Real.sin_sq_add_cos_sq`, `Real.sin_two_mul`, `Real.sin_two_pi_sub`, `Real.sq_sqrt`, `Real.sqrt_eq_zero'`, `Real.sqrt_mul`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `integral_cos`
- Mathlib.Basic (1): `Complex.normSq_apply`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (2): `Matrix.det_fin_two`, `Matrix.trace_fin_two`
- Mathlib.MeasureTheory (11): `Continuous.intervalIntegrable`, `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_mul_sub`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_zero`
- Mathlib.Order (13): `LE.le.eq_or_lt`, `LT.lt.le`, `Set.uIcc_of_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_irrefl`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `ne_of_gt`
- Mathlib.Topology (5): `Continuous.const_add`, `Continuous.const_mul`, `Continuous.fun_neg`, `Continuous.sup`, `continuous_const`

The proof also uses 350 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
