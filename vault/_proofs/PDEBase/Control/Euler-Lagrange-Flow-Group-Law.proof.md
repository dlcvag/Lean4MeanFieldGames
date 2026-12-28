---
note: "Euler-Lagrange-Flow-Group-Law"
lean_digest: "sha256:b2b6b1814d8d8f1ba5145acd808ac55ebbbfd0aa7dbe8e056140e4aba7b98b07"
---

<!-- generated:start -->
# Proof of The group law of the Euler–Lagrange flow

The record of the Lean proof of [[Euler-Lagrange-Flow-Group-Law]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.eulerLagrangeFlow_add`, in `PDEBase.Control.EulerLagrangeFlow`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Euler-Lagrange-Curve-Existence-Uniqueness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (6): `ContDiff.add`, `ContDiff.comp`, `HasDerivAt.comp_add_const`, `contDiff_const`, `contDiff_id`, `deriv_comp_add_const`
- Mathlib.Basic (1): `ExistsUnique.unique`

The proof also uses 88 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
