---
note: "Flux-Derivative-Inverse-Spec"
lean_digest: "sha256:4cbaf24f0fa027743d568262d631822091ef21c36def729de1b6145d6b6bc173"
---

<!-- generated:start -->
# Proof of Regularity and Lipschitz bound for the inverse flux derivative

The record of the Lean proof of [[Flux-Derivative-Inverse-Spec]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.fluxDerivInv_spec`, in `PDEBase.Hyperbolic.RiemannProblem`

## Prerequisites

### Used in the statement

- [[Flux-Derivative-Inverse]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `abs_of_nonneg`, `abs_of_nonpos`, `div_lt_div_of_pos_right`, `div_one`, `le_div_iff₀`, `mul_comm`, `mul_div_cancel_right₀`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_sub`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_pos`
- Mathlib.Analysis (14): `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.iterate_deriv'`, `DifferentiableAt.hasDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.of_local_left_inverse`, `HasDerivAt.sub`, `contDiff_one_iff_deriv`, `hasDerivAt_id`, `monotone_of_deriv_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Logic (2): `Function.leftInverse_invFun`, `Function.rightInverse_invFun`
- Mathlib.Order (16): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `StrictMono.injective`, `StrictMono.monotone`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (7): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.inv₀`, `Metric.continuous_iff`, `Real.dist_eq`, `intermediate_value_Icc`

The proof also uses 288 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
