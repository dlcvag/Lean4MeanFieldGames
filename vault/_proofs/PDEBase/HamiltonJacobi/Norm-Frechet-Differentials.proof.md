---
note: "Norm-Frechet-Differentials"
lean_digest: "sha256:730c3456430b26997b285af7dde10589f7d5f3b847a39eb4cec43745d2b8301b"
---

<!-- generated:start -->
# Proof of Fréchet differentials of the Euclidean norm

The record of the Lean proof of [[Norm-Frechet-Differentials]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.frechetSubdiff_norm_zero`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.frechetSuperdiff_norm_zero`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.frechetDifferentials_norm_of_ne_zero`, in `PDEBase.HamiltonJacobi.EikonalExamples`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Differentiability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `abs_neg`, `abs_of_pos`, `div_one`, `div_pos`, `half_pos`, `mul_le_mul_of_nonneg_right`, `mul_neg_of_pos_of_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_apply`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (21): `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.norm_sq`, `HasGradientAt.gradient`, `PiLp.norm_single`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.sqrt_sq`, `dist_zero_right`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_smul_left`, `inner_smul_right`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_empty_iff_false`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (2): `ContinuousLinearMap.ext`, `Metric.eventually_nhds_iff`

The proof also uses 363 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
