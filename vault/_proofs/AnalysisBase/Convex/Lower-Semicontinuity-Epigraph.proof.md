---
note: "Lower-Semicontinuity-Epigraph"
lean_digest: "sha256:5386bdbecb6a828e424c97699ff57edeb2596e6b4f7d01f009b2db184ad47439"
---

<!-- generated:start -->
# Proof of Lower semicontinuity through the epigraph

The record of the Lean proof of [[Lower-Semicontinuity-Epigraph]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lowerSemicontinuous_iff_closed_real_epigraph`, in `AnalysisBase.Convex.Interfaces`

## Prerequisites

### Used in the statement

- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (1): `Set.ext`
- Mathlib.Order (2): `Set.Iic_bot`, `Set.Iic_top`
- Mathlib.Topology (11): `Continuous.comp`, `Continuous.prodMk`, `IsClosed.preimage`, `LowerSemicontinuous.isClosed_epigraph`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_empty`, `lowerSemicontinuous_iff_isClosed_preimage`

The proof also uses 44 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
