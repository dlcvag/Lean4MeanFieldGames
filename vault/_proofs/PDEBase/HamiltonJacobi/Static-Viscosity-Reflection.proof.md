---
note: "Static-Viscosity-Reflection"
lean_digest: "sha256:e5c6e88ab09d9055f1a622b9347e153e2162d7800b98e9f48aa3d54e709be561"
---

<!-- generated:start -->
# Proof of Reflection of static viscosity sub- and supersolutions under $u \mapsto -u$

The record of the Lean proof of [[Static-Viscosity-Reflection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_neg_iff`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_neg_iff`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_neg_iff`, in `PDEBase.HamiltonJacobi.EikonalExamples`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `neg_neg`
- Mathlib.Analysis (1): `inner_neg_left`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (3): `Filter.Eventually.of_forall`, `Filter.eventually_congr`, `le_of_not_gt`

The proof also uses 124 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
