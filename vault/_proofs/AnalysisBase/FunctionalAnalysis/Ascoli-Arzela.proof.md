---
note: "Ascoli-Arzela"
lean_digest: "sha256:4984c420cf207a733b5840e99461c6df0b7ac8b21a1e289bab5ba06d4196ea40"
---

<!-- generated:start -->
# Proof of The Ascoli--Arzela compactness theorem

The record of the Lean proof of [[Ascoli-Arzela]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isCompact_closure_of_bounded_equicontinuous`, in `AnalysisBase.FunctionalAnalysis.AscoliArzela`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `continuous_norm`, `mem_closedBall_zero_iff`
- Mathlib.Topology (15): `ContinuousMap.norm_coe_le_norm`, `Equicontinuous.closure'`, `Equicontinuous.comp`, `Homeomorph.isCompact_image`, `Isometry.isClosedEmbedding`, `IsometryEquiv.isometry`, `IsometryEquiv.symm_apply_apply`, `Metric.uniformEquicontinuous_iff`, `Topology.IsClosedEmbedding.isClosed_iff_image_isClosed`, `UniformEquicontinuous.equicontinuous`, `closure_minimal`, `continuous_coeFun`, `continuous_const`, `isClosed_closure`, `isClosed_le`

The proof also uses 77 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
