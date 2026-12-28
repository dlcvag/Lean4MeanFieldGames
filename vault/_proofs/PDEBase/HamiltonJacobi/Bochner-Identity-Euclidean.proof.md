---
note: "Bochner-Identity-Euclidean"
lean_digest: "sha256:e9e7b5b3de47c818e134f3e97fcbb1fd41223a67151ae4bc7d29cbf0298257d7"
---

<!-- generated:start -->
# Proof of Bochner's pointwise identity on Euclidean space

The record of the Lean proof of [[Bochner-Identity-Euclidean]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.laplacian_norm_gradient_sq`, in `PDEBase.HamiltonJacobi.BochnerIdentity`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_insert`, `Real.ringHom_apply`, `add_apply`, `mul_comm`, `one_ne_zero`, `smul_apply`, `sum_apply`, `two_ne_zero`, `zero_add`
- Mathlib.Analysis (28): `ContDiffAt.clm_apply`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffAt.laplacian_add`, `ContDiffAt.of_le`, `ContDiffAt.pow`, `ContDiffAt.sum`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `EuclideanSpace.inner_basisFun_real`, `EuclideanSpace.real_norm_sq_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.clm_apply`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.mul`, `HasFDerivAt.smul`, `InnerProductSpace.laplacian_const`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `IsSymmSndFDerivAt.eq`, `contDiffAt_const`, `fderiv_fun_sum`, `hasFDerivAt_const`, `inner_gradient_left`, `iteratedFDeriv_two_apply`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (5): `Finset.induction_on`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Matrix.cons_val_fin_one`, `Nat.cast_one`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (2): `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext`

The proof also uses 278 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
