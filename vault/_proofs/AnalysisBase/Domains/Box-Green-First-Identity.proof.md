---
note: "Box-Green-First-Identity"
lean_digest: "sha256:d69fc7b5921ac75ecca5dd66de80b988ec67e1771dd5531c403c3d611560f957"
---

<!-- generated:start -->
# Proof of Green's first identity on a box

The record of the Lean proof of [[Box-Green-First-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_green_first_identity`, in `AnalysisBase.Domains.BoxGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_ite_eq'`, `Finset.sum_neg_distrib`, `add_apply`, `neg_eq_zero`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_self`, `zero_apply`
- Mathlib.Analysis (12): `ContDiffAt.clm_apply`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.mul`, `ContDiffAt.of_le`, `ContinuousAt.clm_apply`, `DifferentiableAt.hasFDerivAt`, `contDiffAt_const`, `fderiv_fun_const`, `fderiv_fun_mul`
- Mathlib.Data (5): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_empty`, `Set.mem_univ`
- Mathlib.MeasureTheory (7): `ContinuousOn.integrableOn_Icc`, `MeasureTheory.integral_add`, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `measurableSet_Icc`
- Mathlib.Order (1): `LT.lt.le`
- Mathlib.Topology (4): `ContinuousAt.continuousWithinAt`, `ContinuousOn.mul`, `continuousAt_const`, `continuousOn_finsetSum`

The proof also uses 251 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
