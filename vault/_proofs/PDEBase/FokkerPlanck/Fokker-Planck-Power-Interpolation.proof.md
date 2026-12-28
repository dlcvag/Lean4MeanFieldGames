---
note: "Fokker-Planck-Power-Interpolation"
lean_digest: "sha256:be658bdc42f9f90f9b95ef6b1f017bdbc49d2f27e91a1c3fdaa0eaaab81a9f4a"
---

<!-- generated:start -->
# Proof of Hölder interpolation step for the polynomial Fokker–Planck iteration

The record of the Lean proof of [[Fokker-Planck-Power-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_power_interpolation`, in `PDEBase.FokkerPlanck.PowerIteration`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Power-Iteration-Exponent-Relations]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `add_pos'`, `div_nonneg`, `div_one`, `div_pos`, `mul_ne_zero`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_eq_zero`, `one_div`, `one_div_div`, `one_div_one_div`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `two_pos`, `zero_le_one`
- Mathlib.Analysis (8): `Continuous.rpow_const`, `IsCompact.exists_bound_of_continuousOn`, `Real.mul_rpow`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.zero_rpow`
- Mathlib.Basic (2): `Real.holderConjugate_iff`, `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.MeasureTheory (12): `Continuous.aestronglyMeasurable`, `IsCompact.measure_lt_top`, `MeasurableEquiv.measurable`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.measure_mono`, `measurableSet_Ioc`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (5): `Continuous.continuousOn`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `isCompact_univ_pi`

The proof also uses 333 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
