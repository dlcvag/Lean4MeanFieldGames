---
note: "Continuity-Local-Bound"
lean_digest: "sha256:0d9469d629e1899a9d72146fa6f8a90de4f566c2d94241f23808a9255b0b5cc5"
---

<!-- generated:start -->
# Proof of Continuity from a local bound

The record of the Lean proof of [[Continuity-Local-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.continuous_of_dominated_local_upper_bound`, in `AnalysisBase.Convex.Interfaces`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `map_neg`, `neg_le`
- Mathlib.Analysis (3): `AddMonoidHom.continuous_of_isBounded_nhds_zero`, `dist_zero_right`, `norm_neg`
- Mathlib.Order (1): `LE.le.trans`
- Mathlib.Topology (4): `Bornology.IsBounded.subset`, `Metric.ball_mem_nhds`, `Metric.isBounded_Icc`, `Metric.mem_ball`

The proof also uses 52 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
