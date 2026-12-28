---
note: "Gronwall-Bounded-Forward"
lean_digest: "sha256:186426b2443aa625beb750e0b299f25b360477512f14c87c01042511e209f34c"
---

<!-- generated:start -->
# Proof of Forward Gronwall inequality for bounded integrable functions

The record of the Lean proof of [[Gronwall-Bounded-Forward]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.gronwall_bounded_forward`, in `AnalysisBase.TimeSpaces.BoundedGronwall`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_range_succ'`, `Right.add_pos_of_nonneg_of_pos`, `add_comm`, `add_le_add`, `add_zero`, `div_one`, `div_self`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_pow`, `one_mul`, `one_ne_zero`, `pow_zero`, `zero_add`, `zero_le`
- Mathlib.Analysis (2): `Real.sum_le_exp_of_nonneg`, `integral_pow`
- Mathlib.Data (8): `Nat.cast_add`, `Nat.cast_mul`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`, `Nat.factorial_pos`, `Nat.factorial_succ`
- Mathlib.MeasureTheory (10): `Continuous.intervalIntegrable`, `IntervalIntegrable.add`, `IntervalIntegrable.const_mul`, `MeasureTheory.IntegrableOn.mono_set`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_finsetSum`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`
- Mathlib.Order (4): `LE.le.trans`, `Set.Ioc_subset_Ioc_right`, `le_refl`, `ne_of_gt`
- Mathlib.Topology (11): `Continuous.div_const`, `Continuous.mul`, `Continuous.pow`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `FloorSemiring.tendsto_pow_div_factorial_atTop`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `le_of_tendsto_of_tendsto'`, `tendsto_const_nhds`

The proof also uses 241 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
