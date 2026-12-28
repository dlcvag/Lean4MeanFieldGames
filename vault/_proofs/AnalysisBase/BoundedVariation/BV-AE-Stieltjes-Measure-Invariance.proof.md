---
note: "BV-AE-Stieltjes-Measure-Invariance"
lean_digest: "sha256:40952e1246723c01b8b230d0a4c617993d35eaba55d6d8ce00699a60b4c34691"
---

<!-- generated:start -->
# Proof of Almost-everywhere equal BV functions have the same Stieltjes measure

The record of the Lean proof of [[BV-AE-Stieltjes-Measure-Invariance]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_vectorMeasure_eq_of_ae_eq`, in `AnalysisBase.BoundedVariation.Sectional`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (1): `Set.inter_comm`
- Mathlib.MeasureTheory (3): `BoundedVariationOn.vectorMeasure_Icc`, `MeasureTheory.Measure.dense_of_ae`, `MeasureTheory.VectorMeasure.ext_of_Icc`
- Mathlib.Topology (11): `BoundedVariationOn.tendsto_leftLim`, `BoundedVariationOn.tendsto_rightLim`, `Dense.open_subset_closure_inter`, `closure_Ioi`, `closure_minimal`, `frequently_nhdsWithin_iff`, `isClosed_closure`, `isOpen_Ioi`, `leftLim_rightLim`, `mem_closure_iff_frequently`, `tendsto_nhds_unique_of_frequently_eq`

The proof also uses 78 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
