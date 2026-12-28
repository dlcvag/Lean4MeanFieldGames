---
note: "Cauchy-Value-DPP"
lean_digest: "sha256:d6e7ff28d2cfdb251cdc1582ff56c455d679ecd23f936d7e7986b0ef536270bf"
---

<!-- generated:start -->
# Proof of Dynamic programming principle for the value function of the Cauchy problem

The record of the Lean proof of [[Cauchy-Value-DPP]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.cauchyValue_dpp`, in `PDEBase.Control.CauchyValue`
- `PDEBase.Control.cauchyValue_zero`, in `PDEBase.Control.CauchyValue`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `add_assoc`, `add_zero`, `mul_comm`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`
- Mathlib.Data (3): `Nat.cast_zero`, `Set.ext`, `Set.mem_singleton_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (12): `IntervalIntegrable.congr`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_same`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Icc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `csInf_le`, `csInf_singleton`, `le_antisymm`, `le_csInf`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_lt`, `not_le`

The proof also uses 179 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
