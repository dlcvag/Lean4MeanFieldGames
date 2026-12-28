---
note: "Complemented-Iff-Continuous-Projection"
lean_digest: "sha256:97277377681dd5829a721351aaaa3eb989238bdbe69a03059389c01caf45a8be"
---

<!-- generated:start -->
# Proof of Complemented Subspaces via Continuous Projections and Right Inverses

The record of the Lean proof of [[Complemented-Iff-Continuous-Projection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `LinearEquiv.apply_symm_apply`, `Submodule.mem_bot`, `map_add`, `map_sub`, `sub_eq_zero`, `zero_add`
- Mathlib.Analysis (1): `Submodule.IsCompl.isTopCompl_of_isClosed`
- Mathlib.LinearAlgebra (1): `Submodule.mem_sup`
- Mathlib.Order (2): `IsCompl.inf_eq_bot`, `IsCompl.sup_eq_top`
- Mathlib.Topology (7): `ContinuousLinearMap.IsIdempotentElem.isTopCompl`, `ContinuousLinearMap.closedComplemented_ker_of_rightInverse`, `ContinuousLinearMap.ext`, `Submodule.ClosedComplemented.exists_isClosed_isCompl`, `Submodule.IsTopCompl.isClosed'`, `Submodule.isIdempotentElem_projectionL`, `Submodule.range_projectionL`

The proof also uses 94 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
