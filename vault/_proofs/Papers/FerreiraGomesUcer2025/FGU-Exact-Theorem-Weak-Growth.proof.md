---
note: "FGU-Exact-Theorem-Weak-Growth"
lean_digest: "sha256:4f376316ad019467d5cf944d166f58fefd658367fb6cbc4ffb54bea27c1795ff"
---

<!-- generated:start -->
# Proof of Weak solutions under weak growth, in the exact form

The record of the Lean proof of [[FGU-Exact-Theorem-Weak-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `StationaryMFGExact.exists_weakSolution_of_weakGrowth`, in `Papers.FerreiraGomesUcer2025.Exact.Main`

## Prerequisites

### Used in the statement

- [[FGU-Exact-Torus]]
- [[FGU-Exact-Zero-Density]]
- [[FGU-Exact-Growth]]
- [[Mathlib-Measure-Prod]]
- [[FGU-Exact-Monotone-Hamiltonian]]
- [[Mathlib-Integral]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[FGU-Exact-Sobolev-Gradient]]
- [[Mathlib-Integrable]]
- [[FGU-Exact-Solutions]]

### Used only in the proof

- [[Notation]]
- [[FGU-Exponents]]
- [[FGU-Unit-Cube]]
- [[FGU-Periodic-Function]]
- [[FGU-Regularity-H]]
- [[FGU-Monotonicity-Assumption]]
- [[FGU-Smooth-Periodic-Test-Function]]
- [[FGU-Partial-Derivative]]
- [[FGU-Weak-Partial-Derivative]]
- [[FGU-Sobolev-Gradient]]
- [[FGU-Solution-Regularity]]
- [[FGU-Weak-Growth-Assumption]]
- [[FGU-Weak-Test-Pair]]
- [[FGU-Weak-Solution]]

## Theorems used in the proof

- [[Caratheodory-AE-Sections-Of-Product]]
- [[Caratheodory-Measurable-Version]]
- [[FGU-Theorem-Weak-Growth]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Finset.prod_congr`, `Finset.prod_const_one`, `Finset.single_le_sum`, `Finset.sum_congr`, `Int.fract_add_intCast`, `Int.fract_eq_self`, `add_zero`, `div_eq_mul_one_div`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_pos_of_neg_of_neg`, `neg_neg_of_pos`, `one_div_nonneg`, `one_le_div`, `one_pos`, `sq_nonneg`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (6): `Real.abs_le_sqrt`, `Real.norm_eq_abs`, `Real.rpow_le_rpow`, `Real.sqrt_nonneg`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `ENNReal.one_le_ofReal`
- Mathlib.Data (8): `Finset.mem_univ`, `Finset.univ_eq_empty`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_univ_of_forall`, `Set.inter_assoc`, `Set.inter_self`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `Pi.basisFun_apply`
- Mathlib.MeasureTheory (28): `IsOpen.measurableSet`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableSet.univ_pi`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Measure.measure_pos_of_mem_nhds`, `MeasureTheory.Measure.pi_of_empty`, `MeasureTheory.Measure.restrict_apply'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_dirac_eq`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_pi_pi`, `Real.volume_Ico`, `measurableSet_Ico`, `measurable_fract`, `measurable_fst`, `measurable_pi_apply`, `measurable_pi_iff`, `measurable_snd`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.eventually_pure`, `Filter.inter_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_max_right`, `le_of_not_gt`, `le_top`, `max_eq_left`
- Mathlib.Topology (10): `Continuous.comp`, `Continuous.prodMk`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_fst`, `continuous_snd`, `continuous_subtype_val`, `isOpen_lt`

The proof also uses 345 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
