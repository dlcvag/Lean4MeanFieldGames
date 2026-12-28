---
note: "Static-Viscosity-Comparison"
lean_digest: "sha256:6074e41e3cef0cec7568b48e63a25bf52ae4265b9bc242dfbce2295e1cfa7c9f"
---

<!-- generated:start -->
# Proof of Comparison principle for the static Hamilton–Jacobi equation

The record of the Lean proof of [[Static-Viscosity-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.staticViscosity_comparison`, in `PDEBase.HamiltonJacobi.StaticComparison`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Static-Viscosity-Comparison-Modulus]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `mul_assoc`
- Mathlib.Order (2): `Filter.Tendsto.mono_left`, `Filter.tendsto_id`
- Mathlib.Topology (2): `Filter.Tendsto.const_mul`, `nhdsWithin_le_nhds`

The proof also uses 39 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
