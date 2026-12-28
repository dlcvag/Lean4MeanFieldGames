---
note: "Frechet-Differentials-Convex"
lean_digest: "sha256:6125d1e5c4bd835fd66e02d93fb0d4a878c1595faf1194b12b849c4cdd4d34b3"
---

<!-- generated:start -->
# Proof of Convexity of the Fréchet superdifferential and subdifferential

The record of the Lean proof of [[Frechet-Differentials-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convex_frechetSuperdiff`, in `AnalysisBase.Convex.FrechetDifferentials`
- `AnalysisBase.Convex.convex_frechetSubdiff`, in `AnalysisBase.Convex.FrechetDifferentials`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_mul`, `conj_trivial`, `mul_le_mul_of_nonneg_left`, `neg_eq_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (2): `inner_add_left`, `inner_smul_left`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_gt`

The proof also uses 114 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
