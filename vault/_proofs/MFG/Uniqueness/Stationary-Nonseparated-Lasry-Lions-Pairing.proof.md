---
note: "Stationary-Nonseparated-Lasry-Lions-Pairing"
lean_digest: "sha256:8059487f873023f3279480e84f4270842ef5fdf34862628285a5966439c28f3e"
---

<!-- generated:start -->
# Proof of Non-separated stationary Lasry–Lions pairing

The record of the Lean proof of [[Stationary-Nonseparated-Lasry-Lions-Pairing]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_nonseparated_lasryLions_pairing`, in `MFG.Uniqueness.StationaryDensity`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_sub_distrib`, `neg_eq_zero`, `one_le_two`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (10): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.sub`, `Continuous.clm_apply`, `contDiff_const`, `fderiv_fun_sub`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (8): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (1): `Set.Ioc_subset_Icc_self`
- Mathlib.Topology (10): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.neg`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.sub_apply`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`

The proof also uses 249 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
