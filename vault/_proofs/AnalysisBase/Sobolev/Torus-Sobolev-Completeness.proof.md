---
note: "Torus-Sobolev-Completeness"
lean_digest: "sha256:fb3bde99e837ed15269830698c81cf930e0c35dcc328425c96d13e87e1ef27c2"
---

<!-- generated:start -->
# Proof of Completeness of the torus Sobolev space

The record of the Lean proof of [[Torus-Sobolev-Completeness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.weakGradientGraph_closed`, in `AnalysisBase.Sobolev.Torus`
- `AnalysisBase.Sobolev.Torus.instCompleteSpaceSubtypeAmbientMemSubmoduleRealW1p`, in `AnalysisBase.Sobolev.Torus`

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

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `Submodule.coe_iInf`, `zero_add`
- Mathlib.Analysis (4): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Continuous.clm_apply`, `Continuous.norm`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (7): `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.memLp_top_of_bound`, `measurable_subtype_coe`
- Mathlib.Order (3): `Filter.Eventually.of_forall`, `LT.lt.le`, `le_top`
- Mathlib.Topology (8): `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.isClosed_ker`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `isClosed_iInter`, `isCompact_univ_pi`

The proof also uses 193 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
