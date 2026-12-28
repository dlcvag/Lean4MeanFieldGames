---
note: "Line-Convolution-Weak-Derivative"
lean_digest: "sha256:ae22046015e1370ffcb5519b11b5cb06e7c13f4e038c16a999e7c77b04fa5919"
---

<!-- generated:start -->
# Proof of Weak Derivative of a Convolution on $\mathbb{R}$

The record of the Lean proof of [[Line-Convolution-Weak-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.line_convolution_weak_derivative`, in `AnalysisBase.Sobolev.IntervalCharacterizations`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Young-Convolution-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_zero`, `inv_one`, `mul_neg`, `mul_one`, `one_ne_zero`, `sub_add_cancel`
- Mathlib.Analysis (19): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `Continuous.norm`, `DifferentiableAt.hasDerivAt`, `HasCompactSupport.deriv`, `HasCompactSupport.norm`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.deriv`, `MeasureTheory.AEStronglyMeasurable.convolution_integrand`, `MeasureTheory.AEStronglyMeasurable.convolution_integrand_snd`, `contDiff_const`, `contDiff_id`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_mul`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.conjExponent`
- Mathlib.MeasureTheory (19): `Continuous.aestronglyMeasurable`, `Continuous.memLp_of_hasCompactSupport`, `MeasureTheory.AEStronglyMeasurable.comp_fst`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub_right_eq_self`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`
- Mathlib.Topology (1): `HasCompactSupport.comp_homeomorph`

The proof also uses 182 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
