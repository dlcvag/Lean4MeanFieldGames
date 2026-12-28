---
note: "Closed-Hyperplane-Iff-Continuous"
lean_digest: "sha256:7a434c4ad24b90f8d39e29497de23e373dfb18c8df96b39c44e0e131274311b5"
---

<!-- generated:start -->
# Proof of Closed hyperplanes correspond to continuous linear functionals

The record of the Lean proof of [[Closed-Hyperplane-Iff-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isClosed_hyperplane_iff_continuous`, in `AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `LinearMap.ext`, `div_one`, `map_add`, `mul_one`, `one_mul`, `one_ne_zero`, `smul_eq_mul`
- Mathlib.Basic (1): `by_contra`
- Mathlib.Data (1): `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Topology (6): `Continuous.add`, `IsClosed.preimage`, `LinearMap.continuous_iff_isClosed_ker`, `continuous_const`, `continuous_id`, `isClosed_eq`

The proof also uses 127 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
