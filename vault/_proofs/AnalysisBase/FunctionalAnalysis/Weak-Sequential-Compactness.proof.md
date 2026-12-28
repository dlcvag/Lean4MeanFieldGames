---
note: "Weak-Sequential-Compactness"
lean_digest: "sha256:73c58aec1c4ee561bee33104e76db84d2e98dd7a92c438b97ad295178d00ac7a"
---

<!-- generated:start -->
# Proof of Weak sequential compactness

The record of the Lean proof of [[Weak-Sequential-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.Reflexive`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_sub_cancel`
- Mathlib.Analysis (5): `LinearIsometry.norm_map`, `WeakDual.isSeqCompact_closedBall`, `dist_eq_norm`, `dist_zero_right`, `norm_add_le`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_preimage`
- Mathlib.Order (2): `Filter.Tendsto.comp`, `le_of_not_gt`
- Mathlib.Topology (4): `Continuous.tendsto`, `Metric.isBounded_range_iff`, `Metric.mem_closedBall`, `WeakDual.eval_continuous`

The proof also uses 144 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
