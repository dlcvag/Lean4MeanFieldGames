---
note: "Hopf-Lax-Semiconcavity-Uniformly-Convex"
lean_digest: "sha256:c92e014fd44a15a424735f85624e8bffcd15e824c9cda811128017af980b6538"
---

<!-- generated:start -->
# Proof of Semiconcavity of the Hopf–Lax formula for uniformly convex Hamiltonians

The record of the Lean proof of [[Hopf-Lax-Semiconcavity-Uniformly-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex`, in `PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`

## Prerequisites

### Used in the statement

- [[Hopf-Lax-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Even.pow_nonneg`, `add_sub_cancel`, `add_zero`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `inv_nonneg`, `inv_pos_of_pos`, `le_abs_self`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `mul_assoc`, `mul_div_cancel_right₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_abs_le`, `neg_eq_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pow`, `one_smul`, `smul_add`, `sq`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (39): `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.le_slope_of_hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `convexOn_univ_of_deriv2_nonneg`, `dist_eq_norm`, `hasDerivAt_id`, `hasDerivAt_pow`, `inner_add_left`, `inner_add_right`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `mem_closedBall_zero_iff`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (13): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `ciInf_le`, `ciSup_le`, `exists_lt_of_ciInf_lt`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `ne_of_gt`
- Mathlib.Topology (3): `Continuous.continuousOn`, `LipschitzWith.dist_le_mul`, `dist_self`

The proof also uses 454 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
