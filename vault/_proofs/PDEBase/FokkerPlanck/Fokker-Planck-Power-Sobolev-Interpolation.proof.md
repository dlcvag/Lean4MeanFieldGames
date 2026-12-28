---
note: "Fokker-Planck-Power-Sobolev-Interpolation"
lean_digest: "sha256:e3388c4f4e3dc1024a8c96600d3ae965ee7245e61a50bb2b4592b89107ecb23a"
---

<!-- generated:start -->
# Proof of Sobolev interpolation bound for powers of a density

The record of the Lean proof of [[Fokker-Planck-Power-Sobolev-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_power_sobolev_interpolation`, in `PDEBase.FokkerPlanck.PowerIteration`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Power-Iteration-Exponent-Relations]]
- [[Fokker-Planck-Power-Interpolation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_le_mul_of_nonneg_left`, `sq_nonneg`, `zero_le_one`
- Mathlib.Analysis (7): `Real.mul_rpow`, `Real.one_rpow`, `Real.rpow_add_le_add_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.integral_nonneg`
- Mathlib.Order (3): `LT.lt.le`, `le_of_not_gt`, `lt_of_not_ge`

The proof also uses 210 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
