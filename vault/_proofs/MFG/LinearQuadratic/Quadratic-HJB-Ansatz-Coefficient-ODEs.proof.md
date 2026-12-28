---
note: "Quadratic-HJB-Ansatz-Coefficient-ODEs"
lean_digest: "sha256:776b46c9437b0f7f19999ade7f5ca34f4c9dcf61cbf9d0a8c3270c390841a27a"
---

<!-- generated:start -->
# Proof of The quadratic ansatz solves the isotropic linear-quadratic HJB equation iff its coefficients solve three ODEs

The record of the Lean proof of [[Quadratic-HJB-Ansatz-Coefficient-ODEs]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.quadratic_hjb_iff`, in `MFG.LinearQuadratic.QuadraticHJBAnsatz`
- `MFG.LinearQuadratic.quadratic_value_terminal_iff`, in `MFG.LinearQuadratic.QuadraticHJBAnsatz`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `OfNat.ofNat_ne_zero`, `add_apply`, `add_zero`, `mul_pow`, `neg_eq_zero`, `nsmul_eq_mul`, `one_div`, `pow_eq_zero_iff`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `two_ne_zero`, `zero_add`, `zero_pow`
- Mathlib.Analysis (35): `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasDerivAt`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.inner`, `HasDerivAt.mul_const`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasGradientAt.gradient`, `PiLp.norm_single`, `Real.norm_eq_abs`, `finrank_euclideanSpace`, `hasDerivAt_const`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_left`, `inner_neg_right`, `inner_smul_left`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `norm_add_sq_real`, `norm_eq_zero`, `norm_neg`, `norm_smul`, `norm_zero`, `real_inner_comm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `LinearMap.trace_id`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 354 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
