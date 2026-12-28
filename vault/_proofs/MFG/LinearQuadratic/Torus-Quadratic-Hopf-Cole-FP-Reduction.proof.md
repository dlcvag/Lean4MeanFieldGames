---
note: "Torus-Quadratic-Hopf-Cole-FP-Reduction"
lean_digest: "sha256:b723c86cb1989b880c28d17e09e73d442c0b13c9aa659e34a53debf8b2354b15"
---

<!-- generated:start -->
# Proof of Quadratic Hopf–Cole Fokker–Planck reduction on the torus

The record of the Lean proof of [[Torus-Quadratic-Hopf-Cole-FP-Reduction]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.torus_quadratic_hopf_cole_fp_reduction`, in `MFG.LinearQuadratic.TorusQuadratic`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `add_apply`, `add_sub_add_left_eq_sub`, `map_sub`, `mul_one`, `neg_eq_zero`, `smul_apply`, `smul_eq_mul`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (42): `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.sub`, `ContinuousLinearMap.differentiableAt`, `ContinuousLinearMap.hasFDerivAt`, `Differentiable.add`, `DifferentiableAt.comp`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `DifferentiableAt.smul`, `EuclideanSpace.basisFun_apply`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasGradientAt.gradient`, `InnerProductSpace.toDual_apply_apply`, `LinearIsometryEquiv.contDiff`, `LinearMap.trace_eq_sum_inner`, `OrthonormalBasis.sum_inner_mul_inner`, `Real.contDiff_exp`, `Real.exp_pos`, `Real.hasDerivAt_exp`, `Real.log_exp`, `differentiable_const`, `fderiv_fun_mul`, `hasFDerivAt_const`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_left`, `inner_smul_left`, `inner_smul_right`, `norm_add_sq_real`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_right`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Topology (2): `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`

The proof also uses 378 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
