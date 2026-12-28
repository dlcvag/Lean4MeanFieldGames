---
note: "Hopf-Cole-Fokker-Planck-Equivalence"
lean_digest: "sha256:8788730b1c015431a10f59e472956854bca04439f9257341c62317308aa52614"
---

<!-- generated:start -->
# Proof of Time-reversed Hopf–Cole equivalence for the Fokker–Planck equation

The record of the Lean proof of [[Hopf-Cole-Fokker-Planck-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopf_cole_fokker_planck_iff`, in `PDEBase.HamiltonJacobi.HopfCole`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Hopf-Cole-Pointwise-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Real.ringHom_apply`, `add_apply`, `mul_comm`, `smul_apply`, `two_ne_zero`
- Mathlib.Analysis (15): `ContDiffAt.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `EuclideanSpace.inner_basisFun_real`, `HasDerivAt.comp`, `HasDerivAt.log`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasFDerivAt.fderiv`, `HasFDerivAt.smul`, `hasDerivAt_const`, `hasDerivAt_id`, `inner_add_left`, `inner_gradient_left`, `real_inner_smul_left`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `LT.lt.ne'`

The proof also uses 254 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
