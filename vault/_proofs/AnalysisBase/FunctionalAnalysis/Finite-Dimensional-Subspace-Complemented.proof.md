---
note: "Finite-Dimensional-Subspace-Complemented"
lean_digest: "sha256:56b72a4b6db2626ea473ea6fab39a3e5ab1a0b91c985af7c61d49418d9bae1f4"
---

<!-- generated:start -->
# Proof of Closedness and Complementation of Finite-Dimensional Perturbations

The record of the Lean proof of [[Finite-Dimensional-Subspace-Complemented]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.finiteDimensional_subspace_complemented`, in `AnalysisBase.FunctionalAnalysis.FiniteCodimension`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Submodule.inclusion_injective`, `Submodule.mem_bot`, `Submodule.mem_sup_left`, `Submodule.mem_sup_right`, `map_add`, `neg_zero`, `sub_mem`, `zero_add`
- Mathlib.Analysis (2): `Submodule.ClosedComplemented.of_finiteDimensional`, `Submodule.ClosedComplemented.of_isCompl_isClosed`
- Mathlib.LinearAlgebra (5): `FiniteDimensional.of_injective`, `Submodule.exists_isCompl`, `Submodule.mem_sup`, `Submodule.projection_apply_left`, `Submodule.projection_apply_right`
- Mathlib.Order (17): `Codisjoint.eq_top`, `Disjoint.eq_bot`, `Disjoint.le_bot`, `Disjoint.mono_right`, `IsCompl.symm`, `codisjoint_iff`, `disjoint_iff_inf_le`, `inf_assoc`, `inf_comm`, `inf_le_left`, `inf_le_right`, `le_sup_left`, `sup_assoc`, `sup_comm`, `sup_inf_assoc_of_le`, `sup_inf_self`, `top_inf_eq`
- Mathlib.Topology (4): `IsClosed.inter`, `Submodule.ClosedComplemented.exists_isClosed_isCompl`, `Submodule.closed_of_finiteDimensional`, `Submodule.isClosed_sup_finiteDimensional`

The proof also uses 109 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
