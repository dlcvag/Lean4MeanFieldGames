---
note: "Weak-Strong-Continuity-Linear"
lean_digest: "sha256:464476e8bb8aba460458541746ab2f86d96d539a7ebdfde41838fc4e3dbc9829"
---

<!-- generated:start -->
# Proof of Equivalence of Strong and Weak Continuity for Linear Operators

The record of the Lean proof of [[Weak-Strong-Continuity-Linear]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.weak_strong_continuity_linear`, in `AnalysisBase.FunctionalAnalysis.KreinSmulian`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `LinearEquiv.injective`, `LinearEquiv.symm_apply_apply`
- Mathlib.Analysis (1): `LinearMap.continuous_of_seq_closed_graph`
- Mathlib.Order (1): `Filter.Tendsto.comp`
- Mathlib.Topology (2): `Continuous.tendsto`, `tendsto_nhds_unique`

The proof also uses 64 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
