---
note: "Periodic-Cell-Laplacian-IBP-C2"
lean_digest: "sha256:a21b6a7d13618ef2e1691ab55351bae8dd9d3fef527c8738b430c5e8a05c596b"
---

<!-- generated:start -->
# Proof of Periodic cell integration by parts for the Laplacian

The record of the Lean proof of [[Periodic-Cell-Laplacian-IBP-C2]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.periodic_cell_laplacian_ibp_c2`, in `MFG.Uniqueness.LasryLionsMonotone`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Laplacian]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Torus-C1-Cell-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `one_ne_zero`
- Mathlib.Analysis (7): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `Continuous.clm_apply`, `contDiff_const`, `fderiv_comp_add_right`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (7): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_finsetSum`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (1): `Set.Ioc_subset_Icc_self`
- Mathlib.Topology (5): `Continuous.comp`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `continuous_const`, `isCompact_univ_pi`

The proof also uses 161 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
