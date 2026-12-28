---
note: "Bernstein-Identity-Stationary-HJ"
lean_digest: "sha256:8b06784ab1bdaa1b660df3e3cdc865d34d38bbd87881f087fcbe8a0ba2b2cc60"
---

<!-- generated:start -->
# Proof of Bernstein's pointwise identity for the stationary quadratic Hamilton–Jacobi equation

The record of the Lean proof of [[Bernstein-Identity-Stationary-HJ]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.bernstein_identity_stationary_hj`, in `PDEBase.HamiltonJacobi.BochnerIdentity`

## Prerequisites

### Used in the statement

- [[Mathlib-Has-Gradient-At]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Bochner-Identity-Euclidean]]
- [[FDeriv-Norm-Gradient-Squared]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `map_add`, `neg_eq_zero`, `one_div`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (14): `ContDiffAt.of_le`, `DifferentiableAt.hasGradientAt`, `HasFDerivAt.add`, `HasFDerivAt.const_mul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.sub`, `HasGradientAt.congr_of_eventuallyEq`, `HasGradientAt.gradient`, `HasGradientAt.hasFDerivAt`, `hasFDerivAt_const`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_right`, `real_inner_smul_right`, `toDual_gradient`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`

The proof also uses 266 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
