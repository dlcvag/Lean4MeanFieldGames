---
note: "Viscous-HJ-Classical-Comparison"
lean_digest: "sha256:1962250c7fca96e42bb15ec083a7954fd06498144dd7443561e136f5c6aa730a"
---

<!-- generated:start -->
# Proof of Classical comparison principle for viscous Hamilton–Jacobi equations

The record of the Lean proof of [[Viscous-HJ-Classical-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscous_hj_classical_comparison`, in `PDEBase.HamiltonJacobi.ClassicalComparison`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Viscous-HJ-Classical-Comparison-Time-Dependent]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `DifferentiableWithinAt.differentiableAt`, `derivWithin_of_mem_nhds`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (3): `Filter.mem_of_superset`, `Set.Ioo_subset_Ico_self`, `le_of_not_gt`
- Mathlib.Topology (1): `Ioo_mem_nhds`

The proof also uses 131 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
