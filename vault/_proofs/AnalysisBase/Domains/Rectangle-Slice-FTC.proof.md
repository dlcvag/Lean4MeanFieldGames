---
note: "Rectangle-Slice-FTC"
lean_digest: "sha256:406e763c7ced301ed4f3e9335673e070c9d04184331f6e697d5147045062c9b5"
---

<!-- generated:start -->
# Proof of Fundamental theorem of calculus on the slices of a rectangle

The record of the Lean proof of [[Rectangle-Slice-FTC]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_ftc_slice_snd`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_ftc_slice_fst`, in `AnalysisBase.Domains.RectangleCalculus`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (3): `ContDiffOn.continuousOn`, `HasDerivAt.hasDerivWithinAt`, `HasDerivWithinAt.hasDerivAt`
- Mathlib.MeasureTheory (2): `ContinuousOn.intervalIntegrable`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right`
- Mathlib.Order (6): `Set.Ioo_subset_Icc_self`, `Set.uIcc_subset_Icc`, `le_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `max_le`
- Mathlib.Topology (7): `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousOn.comp`, `ContinuousOn.mono`, `Icc_mem_nhds`, `continuous_const`, `continuous_id`

The proof also uses 83 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
