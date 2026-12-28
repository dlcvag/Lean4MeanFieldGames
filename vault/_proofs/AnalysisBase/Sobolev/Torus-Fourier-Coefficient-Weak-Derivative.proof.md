---
note: "Torus-Fourier-Coefficient-Weak-Derivative"
lean_digest: "sha256:e82a019e5dfadeb04e48ef70d904e111bcd7a39d88d045fda9d403adedb92586"
---

<!-- generated:start -->
# Proof of Fourier coefficients of weak derivatives on the torus

The record of the Lean proof of [[Torus-Fourier-Coefficient-Weak-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_mFourierCoeff_gradient`, in `AnalysisBase.Sobolev.TorusFourier`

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

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Strong-Dual]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Finset.sum_mul`, `add_zero`, `div_one`, `mul_comm`, `mul_ite`, `mul_one`, `neg_eq_zero`, `neg_mul`, `neg_zero`, `one_mul`, `smul_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `sum_apply`, `zero_add`, `zero_sub`
- Mathlib.Analysis (27): `Complex.exp_mul_I`, `Complex.exp_sum`, `Complex.ofReal_cos`, `Complex.ofReal_sin`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.mul`, `ContDiff.sum`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sum`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_apply`, `Real.contDiff_cos`, `Real.contDiff_sin`, `Real.hasDerivAt_cos`, `Real.hasDerivAt_sin`, `UnitAddTorus.integral_preimage`, `contDiff_apply`, `contDiff_const`, `fderiv_comp_add_right`, `fourier_coe_apply`
- Mathlib.Basic (11): `Complex.ext`, `Complex.mul_I_im`, `Complex.mul_I_re`, `Complex.mul_im`, `Complex.mul_re`, `Complex.ofReal_intCast`, `Complex.ofReal_mul`, `Complex.ofReal_neg`, `Complex.ofReal_ofNat`, `Complex.ofReal_one`, `Complex.ofReal_sum`
- Mathlib.Data (3): `Int.cast_neg`, `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (16): `Continuous.measurable`, `ContinuousLinearMap.integrable_comp`, `ContinuousLinearMap.integral_comp_comm`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.memLp_top_of_bound`, `PiLp.volume_preserving_toLp`, `measurable_subtype_coe`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `LT.lt.le`
- Mathlib.Topology (8): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `isCompact_univ_pi`

The proof also uses 354 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
