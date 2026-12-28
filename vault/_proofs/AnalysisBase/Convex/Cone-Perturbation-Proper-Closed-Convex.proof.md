---
note: "Cone-Perturbation-Proper-Closed-Convex"
lean_digest: "sha256:99516cf009ce94583d480852197003a39dd29d2dd2a73b8110cdfdf22af0979e"
---

<!-- generated:start -->
# Proof of Cone-constraint perturbation function is proper, closed, and convex

The record of the Lean proof of [[Cone-Perturbation-Proper-Closed-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn`, in `AnalysisBase.Convex.ConeConstraints`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cone-Constraint-Sets-Closed-Convex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `Submodule.zero_mem`, `sub_self`
- Mathlib.Data (3): `Set.ext`, `Set.mem_empty_iff_false`, `Set.mem_preimage`
- Mathlib.Order (3): `Set.Iic_top`, `Set.mem_Iic`, `le_bot_iff`
- Mathlib.Topology (6): `IsClosed.inter`, `IsClosed.prod`, `isClosed_empty`, `isClosed_univ`, `lowerSemicontinuousOn_iff_preimage_Iic`, `lowerSemicontinuous_iff_isClosed_preimage`

The proof also uses 121 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
