---
note: "Reflexive-Weakly-Sequentially-Complete"
lean_digest: "sha256:6701a27d0bb6dbee26a8e93487beb067f6cca17eb5a512ca957c545dbf6ffcca"
---

<!-- generated:start -->
# Proof of Reflexive spaces are weakly sequentially complete

The record of the Lean proof of [[Reflexive-Weakly-Sequentially-Complete]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_weakly_tendsto_of_weakly_cauchy_of_reflexive`, in `AnalysisBase.FunctionalAnalysis.WeakSequentialCompleteness`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Eberlein-Smulian-Sequential]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (3): `LinearIsometry.norm_map`, `banach_steinhaus`, `isBounded_iff_forall_norm_le`
- Mathlib.Order (2): `Filter.Tendsto.comp`, `StrictMono.tendsto_atTop`
- Mathlib.Topology (3): `CauchySeq.isBounded_range`, `cauchySeq_tendsto_of_complete`, `tendsto_nhds_unique`

The proof also uses 103 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
