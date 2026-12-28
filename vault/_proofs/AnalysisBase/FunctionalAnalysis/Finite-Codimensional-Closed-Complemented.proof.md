---
note: "Finite-Codimensional-Closed-Complemented"
lean_digest: "sha256:85b859871a471a111bc199c6570ead0a727b9ed317d3728d4262fb023615372d"
---

<!-- generated:start -->
# Proof of Topological Complement of a Finite-Codimensional Closed Subspace inside a Dense Subspace

The record of the Lean proof of [[Finite-Codimensional-Closed-Complemented]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.finite_codimensional_closed_complemented`, in `AnalysisBase.FunctionalAnalysis.FiniteCodimension`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Submodule.mem_bot`, `Submodule.mem_map_of_mem`, `Submodule.mem_sup_left`, `Submodule.mem_sup_right`, `add_zero`, `neg_zero`, `sub_mem`, `zero_add`
- Mathlib.Data (2): `Nat.strong_induction_on`, `Set.mem_univ`
- Mathlib.LinearAlgebra (9): `LinearEquiv.finrank_eq`, `Submodule.Quotient.mk_eq_zero`, `Submodule.disjoint_span_singleton_of_notMem`, `Submodule.finrank_eq_zero`, `Submodule.finrank_quotient_add_finrank`, `Submodule.mem_span_singleton_self`, `Submodule.mem_sup`, `Submodule.mkQ_apply`, `Submodule.span_singleton_le_iff_mem`
- Mathlib.Order (10): `Codisjoint.eq_top`, `Disjoint.eq_bot`, `bot_le`, `codisjoint_iff`, `disjoint_iff_inf_le`, `eq_top_iff`, `isCompl_top_bot`, `le_sup_left`, `sup_assoc`, `sup_le`
- Mathlib.RingTheory (1): `Submodule.CoFG.of_le`
- Mathlib.Topology (5): `Dense.closure_eq`, `IsClosed.closure_eq`, `Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional`, `Submodule.isClosed_sup_finiteDimensional`, `closure_mono`

The proof also uses 171 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
