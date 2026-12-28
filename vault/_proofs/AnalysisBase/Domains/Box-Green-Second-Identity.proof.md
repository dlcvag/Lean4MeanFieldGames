---
note: "Box-Green-Second-Identity"
lean_digest: "sha256:bff30c30492218493ec6fe767f9e1de70f5d74074c557f0de8e1e6a87210c9f2"
---

<!-- generated:start -->
# Proof of Green's second identity on a box

The record of the Lean proof of [[Box-Green-Second-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_green_second_identity`, in `AnalysisBase.Domains.BoxGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Green-First-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.sum_congr`, `Finset.sum_sub_distrib`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (7): `ContDiffAt.clm_apply`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.fderiv_right`, `ContDiffAt.of_le`, `ContinuousAt.clm_apply`, `contDiffAt_const`
- Mathlib.Data (5): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (2): `ContinuousOn.integrableOn_Icc`, `MeasureTheory.integral_sub`
- Mathlib.Order (1): `le_rfl`
- Mathlib.Topology (9): `Continuous.continuousOn`, `Continuous.finInsertNth`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.comp`, `ContinuousOn.mul`, `continuousAt_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_id`

The proof also uses 209 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
