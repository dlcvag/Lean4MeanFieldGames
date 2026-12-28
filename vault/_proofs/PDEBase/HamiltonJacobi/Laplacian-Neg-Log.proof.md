---
note: "Laplacian-Neg-Log"
lean_digest: "sha256:84ab88a5ba8c8f1e3eb7ffa255300440b22bb36c45c1cac0effa4d8e6ee2b928"
---

<!-- generated:start -->
# Proof of Gradient and Laplacian of the negative logarithm

The record of the Lean proof of [[Laplacian-Neg-Log]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.laplacian_neg_log`, in `PDEBase.HamiltonJacobi.HopfCole`

## Prerequisites

### Used in the statement

- [[Mathlib-Has-Gradient-At]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_neg_distrib`, `add_apply`, `div_one`, `mul_neg`, `mul_one`, `neg_apply`, `neg_div`, `neg_mul`, `neg_smul`, `one_mul`, `one_ne_zero`, `smul_apply`, `two_ne_zero`
- Mathlib.Analysis (21): `ContDiffAt.continuousAt`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.fderiv_right`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `EuclideanSpace.inner_basisFun_real`, `EuclideanSpace.real_norm_sq_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.log`, `HasFDerivAt.neg`, `HasFDerivAt.smul`, `HasGradientAt.gradient`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `hasDerivAt_inv`, `hasGradientAt_iff_hasFDerivAt`, `inner_gradient_left`, `iteratedFDeriv_two_apply`, `toDual_gradient`
- Mathlib.Data (2): `Matrix.cons_val_fin_one`, `Nat.cast_one`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`
- Mathlib.Topology (2): `ContinuousLinearMap.ext`, `Ioi_mem_nhds`

The proof also uses 341 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
