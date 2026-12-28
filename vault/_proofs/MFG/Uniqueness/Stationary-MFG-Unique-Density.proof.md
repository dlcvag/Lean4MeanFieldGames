---
note: "Stationary-MFG-Unique-Density"
lean_digest: "sha256:7d8f486c9a327899d719d4e3d9311171bc5858a31b6ba5c514eaad96146be1f1"
---

<!-- generated:start -->
# Proof of Uniqueness of the density for the stationary MFG system

The record of the Lean proof of [[Stationary-MFG-Unique-Density]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_mfg_unique_density`, in `MFG.Uniqueness.StationaryDensity`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Bregman-Lasry-Lions-Nonnegativity]]
- [[Stationary-Lasry-Lions-Pairing]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `one_le_two`, `one_ne_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (3): `ContDiff.continuous_fderiv`, `ContDiff.of_le`, `Continuous.clm_apply`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.Logic (1): `Function.ne_iff`
- Mathlib.MeasureTheory (8): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_nonneg`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (1): `Set.Ioc_subset_Icc_self`
- Mathlib.Topology (9): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.neg`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`

The proof also uses 215 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
