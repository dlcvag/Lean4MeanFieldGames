---
note: "Stationary-Weak-Fokker-Planck-Of-Classical"
lean_digest: "sha256:83e926e4504d5dbe69837181d71fa33e3f8780f6ef13737ac8724174ce4ebff0"
---

<!-- generated:start -->
# Proof of Classical stationary transport equation with a C1 periodic drift implies the weak formulation

The record of the Lean proof of [[Stationary-Weak-Fokker-Planck-Of-Classical]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_weakFP_of_classical`, in `MFG.Uniqueness.StationaryDensity`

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

- [[Torus-C1-Cell-Integration-By-Parts]]
- [[Periodic-Cell-Laplacian-IBP-C2]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `mul_comm`, `neg_eq_zero`, `one_le_two`, `one_ne_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (8): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `Continuous.clm_apply`, `contDiff_const`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (12): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `Set.Ioc_subset_Icc_self`
- Mathlib.Topology (6): `Continuous.comp`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`

The proof also uses 246 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
