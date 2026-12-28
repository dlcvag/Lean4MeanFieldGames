---
note: "Variation-Monotone-Domain"
lean_digest: "sha256:b87c24d7d98250adf1197ff82b5f83a4ba207dad0bfa1fb45aafbdc35549b13a"
---

<!-- generated:start -->
# Proof of Domain monotonicity of the variation

The record of the Lean proof of [[Variation-Monotone-Domain]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_monotone_domain`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `Finset.sum_const_zero`, `zero_apply`
- Mathlib.Analysis (1): `fderiv_of_notMem_tsupport`
- Mathlib.MeasureTheory (1): `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (3): `LE.le.trans`, `iSup_le`, `le_iSup`
- Mathlib.Topology (1): `tsupport_comp_subset`

The proof also uses 87 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
