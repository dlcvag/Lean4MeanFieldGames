---
note: "Torus-Sobolev-Weak-Limit-Closure"
lean_digest: "sha256:d3092cd90e91cb3413ec2109a609764a974e8903ac1709077dd0f167d411254d"
---

<!-- generated:start -->
# Proof of Weak limits preserve torus weak derivatives

The record of the Lean proof of [[Torus-Sobolev-Weak-Limit-Closure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit`, in `AnalysisBase.Sobolev.Torus`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]
- [[Torus-Weak-Derivative]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `LinearMap.mem_ker`, `Submodule.mem_iInf`, `zero_add`
- Mathlib.Analysis (4): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `Continuous.clm_apply`, `Continuous.norm`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (7): `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.memLp_top_of_bound`, `measurable_subtype_coe`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.Tendsto.congr`, `LT.lt.le`, `le_top`
- Mathlib.Topology (9): `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `isCompact_univ_pi`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 193 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
