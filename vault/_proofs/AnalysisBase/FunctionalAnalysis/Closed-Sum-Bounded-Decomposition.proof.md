---
note: "Closed-Sum-Bounded-Decomposition"
lean_digest: "sha256:9a58c254d3042e1c2027238eb4cbbacfc3ea99eff377b4a79698a030a67d7795"
---

<!-- generated:start -->
# Proof of Bounded Decomposition in a Closed Sum of Closed Subspaces

The record of the Lean proof of [[Closed-Sum-Bounded-Decomposition]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_decomposition_norm_le_of_isClosed_add`, in `AnalysisBase.FunctionalAnalysis.MazurComplements`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Real.ringHom_apply`, `Submodule.add_eq_sup`, `Submodule.add_mem_sup`, `add_add_add_comm`, `add_le_add`, `smul_add`, `two_mul`
- Mathlib.Analysis (4): `ContinuousLinearMap.exists_preimage_norm_le`, `norm_add_le`, `norm_fst_le`, `norm_snd_le`
- Mathlib.LinearAlgebra (1): `Submodule.mem_sup`
- Mathlib.Order (2): `LE.le.trans`, `LT.lt.le`

The proof also uses 98 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
