---
note: "Maximal-Monotone-Symmetric-Is-Self-Adjoint"
lean_digest: "sha256:f8c8dd0fdc7de76e0b534f5a5066b78926a969b1c0cb45c3fea1d0f755f7a0cc"
---

<!-- generated:start -->
# Proof of A symmetric maximal monotone linear operator is self-adjoint

The record of the Lean proof of [[Maximal-Monotone-Symmetric-Is-Self-Adjoint]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint`, in `AnalysisBase.Monotone.MaximalMonotoneAdjoint`

## Prerequisites

### Used in the statement

- [[Monotone-Linear-Operator]]
- [[Maximal-Monotone-Linear-Operator]]

### Used only in the proof

- [[Notation]]
- [[Monotone-Resolvent]]

## Theorems used in the proof

- [[Maximal-Monotone-Dense-Closed-Resolvent]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `sub_eq_zero`, `sub_self`
- Mathlib.Analysis (7): `LinearPMap.IsFormalAdjoint.le_adjoint`, `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.isSelfAdjoint_def`, `inner_add_left`, `inner_add_right`, `inner_self_eq_zero`, `inner_sub_left`
- Mathlib.LinearAlgebra (1): `LinearPMap.eq_of_le_of_domain_eq`
- Mathlib.Order (1): `le_antisymm`

The proof also uses 64 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
