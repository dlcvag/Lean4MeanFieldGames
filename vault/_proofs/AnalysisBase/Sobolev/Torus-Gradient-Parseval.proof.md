---
note: "Torus-Gradient-Parseval"
lean_digest: "sha256:014c11e1fcccd75200fdb0aeb04f96facf6bc807c3b0303bbf1781cd3f6803c0"
---

<!-- generated:start -->
# Proof of Parseval identity for the weak gradient on the torus

The record of the Lean proof of [[Torus-Gradient-Parseval]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_gradient_parseval`, in `AnalysisBase.Sobolev.TorusFourier`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Torus-Fourier-Coefficient-Weak-Derivative]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_mul`, `Real.ringHom_apply`, `inv_mul_cancel₀`, `mul_assoc`, `mul_inv_cancel₀`, `mul_one`, `mul_pos`, `mul_pow`, `one_mul`, `pow_pos`, `sq_abs`
- Mathlib.Analysis (10): `Complex.norm_I`, `Complex.norm_intCast`, `Complex.norm_ofNat`, `Complex.norm_of_nonneg`, `Complex.norm_real`, `RCLike.re_to_real`, `Real.pi_pos`, `UnitAddTorus.hasSum_sq_mFourierCoeff`, `inner_self_eq_norm_sq_to_K`, `norm_mul`
- Mathlib.MeasureTheory (3): `ContinuousLinearMap.coeFn_compLp`, `MeasureTheory.L2.inner_def`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `ne_of_gt`
- Mathlib.Topology (4): `HasSum.congr_fun`, `HasSum.mul_left`, `HasSum.tsum_eq`, `hasSum_sum`

The proof also uses 215 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
