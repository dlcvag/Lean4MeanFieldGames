---
note: "Compact-Operator-Weak-To-Norm"
lean_digest: "sha256:011d773ee6ac392f2cec6832860140313e9d6e7a9876d129e82ad21b252c958c"
---

<!-- generated:start -->
# Proof of Compact Operators Map Weakly Convergent Sequences to Norm-Convergent Sequences

The record of the Lean proof of [[Compact-Operator-Weak-To-Norm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.tendsto_of_isCompactOperator_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `map_sub`, `sub_ne_zero`, `sub_self`
- Mathlib.Analysis (7): `IsCompactOperator.image_subset_compact_of_bounded`, `LinearIsometry.norm_map`, `RCLike.ofReal_eq_zero`, `banach_steinhaus`, `exists_dual_vector`, `isBounded_iff_forall_norm_le`, `norm_ne_zero_iff`
- Mathlib.Order (7): `Filter.Eventually.exists`, `Filter.Tendsto.comp`, `Filter.extraction_of_frequently_atTop`, `Filter.frequently_atTop`, `StrictMono.comp`, `StrictMono.tendsto_atTop`, `not_lt_of_ge`
- Mathlib.Topology (6): `Continuous.tendsto`, `IsCompact.tendsto_subseq`, `Metric.isBounded_range_of_tendsto`, `Metric.tendsto_atTop`, `Metric.tendsto_nhds`, `tendsto_nhds_unique`

The proof also uses 120 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
