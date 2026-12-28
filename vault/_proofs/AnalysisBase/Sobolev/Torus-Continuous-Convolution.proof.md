---
note: "Torus-Continuous-Convolution"
lean_digest: "sha256:599133e8ce3ccf62236424120a6633df3612833183bbbf572a4f12319c8f99c7"
---

<!-- generated:start -->
# Proof of Continuity of torus convolution with a continuous kernel

The record of the Lean proof of [[Torus-Continuous-Convolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusDensity.continuous_convolution`, in `AnalysisBase.Sobolev.TorusDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Torus-Measure]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`
- Mathlib.MeasureTheory (5): `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.measurePreserving_pi`
- Mathlib.Topology (1): `HasCompactSupport.of_compactSpace`

The proof also uses 124 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
