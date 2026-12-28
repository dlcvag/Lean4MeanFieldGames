---
note: "Cylinder-Sobolev-Value-Injective"
lean_digest: "sha256:268d65bacde26dbe60c43e9e01b64a50833268251ad78127c5cd80975dab51b4"
---

<!-- generated:start -->
# Proof of A cylinder Sobolev jet is determined by its value

The record of the Lean proof of [[Cylinder-Sobolev-Value-Injective]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Cylinder.valueMap_injective`, in `AnalysisBase.Sobolev.Cylinder`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Cylinder-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Cylinder-Weak-Derivatives]]

## Theorems used in the proof

- [[Cylinder-Weak-Space-Derivative-Unique]]
- [[Cylinder-Weak-Time-Derivative-Unique]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `LinearMap.mem_ker`, `Submodule.mem_iInf`, `add_apply`, `eq_neg_iff_add_eq_zero`, `eq_neg_of_add_eq_zero_left`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (8): `ContinuousLinearMap.lpPairing_eq_integral`, `MeasureTheory.Lp.ext_iff`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (2): `Filter.EventuallyEq.mul`, `le_top`

The proof also uses 138 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
