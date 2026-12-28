---
note: "Hopf-Cole-Pointwise-Equivalence"
lean_digest: "sha256:903f1e70d795eb3c2ac3ebf3c0e59a17beec94c5c47c2a76f8072084f52f1b2a"
---

<!-- generated:start -->
# Proof of Pointwise Hopf–Cole equivalence for quadratic Hamilton–Jacobi equations

The record of the Lean proof of [[Hopf-Cole-Pointwise-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopf_cole_iff`, in `PDEBase.HamiltonJacobi.HopfCole`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]

## Theorems used in the proof

- [[Laplacian-Neg-Log]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `div_one`, `mul_neg`, `mul_one`, `neg_div`, `neg_eq_zero`, `neg_mul`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (4): `HasDerivAt.log`, `HasDerivAt.neg`, `HasGradientAt.gradient`, `real_inner_smul_right`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `LT.lt.ne'`

The proof also uses 239 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
