---
note: "Lipschitz-Weak-Gradient"
lean_digest: "sha256:3f8a51c7ce6e1e5b50f3c371c022131126b701be6534629273fe8abc52256a10"
---

<!-- generated:start -->
# Proof of Lipschitz functions have essentially bounded weak gradients

The record of the Lean proof of [[Lipschitz-Weak-Gradient]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.lipschitz_weak_gradient`, in `AnalysisBase.Sobolev.LipschitzWeak`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Pi.single_apply`, `Real.ringHom_apply`, `abs_mul_abs_self`, `le_abs_self`, `le_of_mul_le_mul_right`, `map_neg`, `map_sum`, `mul_ite`, `mul_one`, `neg_eq_zero`, `one_ne_zero`, `sq`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (15): `ContDiff.differentiable`, `ContDiff.lipschitzWith_of_hasCompactSupport`, `ContinuousLinearMap.le_opNorm`, `Differentiable.differentiableAt`, `DifferentiableAt.lineDeriv_eq_fderiv`, `LipschitzWith.ae_differentiableAt`, `LipschitzWith.integral_lineDeriv_mul_eq`, `LipschitzWith.locallyIntegrable_lineDeriv`, `PiLp.ext`, `PiLp.inner_apply`, `WithLp.ofLp_sum`, `inner_self_eq_norm_sq_to_K`, `norm_fderiv_le_of_lipschitz`, `norm_nonneg`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (7): `Continuous.locallyIntegrable`, `ContinuousLinearMap.integrableAtFilter_comp`, `MeasureTheory.LocallyIntegrable.congr`, `MeasureTheory.ae_of_all`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.locallyIntegrable_finsetSum`
- Mathlib.Order (4): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `lt_of_le_of_ne`
- Mathlib.Topology (1): `LipschitzWith.continuous`

The proof also uses 240 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
