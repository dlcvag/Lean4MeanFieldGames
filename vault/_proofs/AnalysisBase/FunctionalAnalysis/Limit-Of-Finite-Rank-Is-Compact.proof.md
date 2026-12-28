---
note: "Limit-Of-Finite-Rank-Is-Compact"
lean_digest: "sha256:2db59065228128e4ba2c3f1cf7d41aadeb209abe3643476013cfe79140fa0fcb"
---

<!-- generated:start -->
# Proof of Operator-norm limits of finite-rank operators are compact

The record of the Lean proof of [[Limit-Of-Finite-Rank-Is-Compact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isCompact_closure_image_closedBall_of_tendsto_finiteRank`, in `AnalysisBase.FunctionalAnalysis.CompactOperatorBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `one_pos`
- Mathlib.Analysis (5): `IsCompactOperator.clm_comp`, `isCompactOperator_iff_isCompact_closure_image_closedBall`, `isCompactOperator_of_locallyCompactSpace_dom`, `isCompactOperator_of_tendsto`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Order (1): `Filter.Eventually.of_forall`

The proof also uses 84 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
