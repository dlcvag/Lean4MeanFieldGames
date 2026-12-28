---
note: "FDeriv-Norm-Gradient-Squared"
lean_digest: "sha256:a6ef78758fd6b0661274d9a0b8ae6a3cdb9ac7751a173e72256c4e7891aa4d54"
---

<!-- generated:start -->
# Proof of First Fréchet derivative of the squared gradient norm

The record of the Lean proof of [[FDeriv-Norm-Gradient-Squared]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hasFDerivAt_norm_gradient_sq`, in `PDEBase.HamiltonJacobi.BochnerIdentity`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Finset.mul_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `add_apply`, `map_sum`, `one_ne_zero`, `smul_apply`, `smul_eq_mul`, `sum_apply`, `zero_add`
- Mathlib.Analysis (15): `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `EuclideanSpace.inner_basisFun_real`, `EuclideanSpace.real_norm_sq_eq`, `HasFDerivAt.clm_apply`, `HasFDerivAt.mul`, `HasFDerivAt.sum`, `IsSymmSndFDerivAt.eq`, `OrthonormalBasis.sum_repr`, `hasFDerivAt_const`, `inner_gradient_left`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Topology (2): `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext`

The proof also uses 224 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
