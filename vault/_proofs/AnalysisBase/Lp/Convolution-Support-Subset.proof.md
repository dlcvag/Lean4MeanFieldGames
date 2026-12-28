---
note: "Convolution-Support-Subset"
lean_digest: "sha256:e8a92b6e719d82b61e2667faa6b78ae4befd41b1dfcd0cc452c12a1598508b66"
---

<!-- generated:start -->
# Proof of Pointwise support of a convolution

The record of the Lean proof of [[Convolution-Support-Subset]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.convolution_support_subset`, in `AnalysisBase.Lp.Mollification`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Set.add_subset_add`
- Mathlib.Analysis (2): `HasCompactSupport.convolution`, `MeasureTheory.support_convolution_subset`
- Mathlib.Order (2): `Eq.subset`, `LE.le.trans`
- Mathlib.Topology (5): `IsClosed.add_left_of_isCompact`, `IsClosed.closure_eq`, `closure_mono`, `isClosed_tsupport`, `subset_closure`

The proof also uses 70 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
