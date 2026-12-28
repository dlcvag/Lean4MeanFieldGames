---
note: "Gibbs-Boltzmann-Stationary-Fokker-Planck"
lean_digest: "sha256:47bf3ceb4311b083f906bc7359381764bd19361ccae2505a3b526b6141c131d7"
---

<!-- generated:start -->
# Proof of Gibbs–Boltzmann stationary Fokker–Planck identity

The record of the Lean proof of [[Gibbs-Boltzmann-Stationary-Fokker-Planck]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp`, in `MFG.LinearQuadratic.StationaryIsotropic`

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

- Mathlib.Algebra (11): `add_comm`, `div_one`, `eq_neg_iff_add_eq_zero`, `mul_neg`, `neg_add_cancel`, `neg_smul`, `one_mul`, `one_ne_zero`, `smul_apply`, `smul_eq_mul`, `smul_smul`
- Mathlib.Analysis (23): `ContDiff.comp`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.neg`, `DifferentiableAt.hasGradientAt`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.div_const`, `HasDerivAt.neg`, `HasFDerivAt.congr_fderiv`, `HasGradientAt.gradient`, `LinearIsometryEquiv.contDiff`, `Real.contDiff_exp`, `Real.hasDerivAt_exp`, `contDiff_const`, `fderiv_const_smul`, `hasDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_smul_left`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (1): `ne_of_gt`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 283 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
