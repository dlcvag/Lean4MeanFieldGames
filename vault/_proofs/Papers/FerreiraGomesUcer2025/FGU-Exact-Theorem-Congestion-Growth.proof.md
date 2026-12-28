---
note: "FGU-Exact-Theorem-Congestion-Growth"
lean_digest: "sha256:9be37a696806684d15c6283e049c1d05d2da9bc594277621e30712a451a8692b"
---

<!-- generated:start -->
# Proof of Strong solutions under congestion growth, in the exact form

The record of the Lean proof of [[FGU-Exact-Theorem-Congestion-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `StationaryMFGExact.exists_strongSolution_of_congestionGrowth`, in `Papers.FerreiraGomesUcer2025.Exact.Main`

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
- [[FGU-Unit-Cube]]
- [[FGU-Limiting-Flux]]
- [[FGU-Congestion-Growth-Assumption]]
- [[FGU-Exponents]]
- [[FGU-Extended-Hamiltonian]]
- [[FGU-Periodic-Function]]
- [[FGU-Regularity-H]]
- [[FGU-Monotonicity-Assumption]]
- [[FGU-Smooth-Periodic-Test-Function]]
- [[FGU-Partial-Derivative]]
- [[FGU-Weak-Partial-Derivative]]
- [[FGU-Sobolev-Gradient]]
- [[FGU-Solution-Regularity]]
- [[FGU-Strong-HJB-Condition]]
- [[FGU-Strong-Transport-Condition]]
- [[FGU-Strong-Solution]]

## Theorems used in the proof

- [[Caratheodory-AE-Sections-Of-Product]]
- [[Caratheodory-Measurable-Version]]
- [[FGU-Theorem-Congestion-Growth]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Finset.prod_congr`, `Finset.prod_const_one`, `Finset.single_le_sum`, `Finset.sum_const`, `Finset.sum_le_sum`, `Int.fract_add_intCast`, `Int.fract_eq_self`, `Matrix.zero_empty`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_le_add`, `add_nonneg`, `add_zero`, `div_eq_mul_inv`, `div_nonneg`, `inv_anti₀`, `inv_nonneg`, `le_mul_of_one_le_right`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div`, `one_div_nonneg`, `one_le_div`, `one_pos`, `pow_le_pow_left₀`, `sq_abs`, `sq_nonneg`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (11): `Real.abs_le_sqrt`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.one_le_rpow`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.sqrt_le_iff`, `Real.sqrt_nonneg`, `norm_le_pi_norm`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `ENNReal.one_le_ofReal`
- Mathlib.Data (11): `Finset.card_univ`, `Finset.mem_univ`, `Fintype.card_fin`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_univ_of_forall`, `Set.inter_assoc`, `Set.inter_self`, `Set.mem_univ`
- Mathlib.LinearAlgebra (2): `Matrix.dotProduct_of_isEmpty`, `Pi.basisFun_apply`
- Mathlib.MeasureTheory (29): `IsOpen.measurableSet`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableSet.univ_pi`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Measure.measure_pos_of_mem_nhds`, `MeasureTheory.Measure.pi_of_empty`, `MeasureTheory.Measure.restrict_apply'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_dirac_eq`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_pi_pi`, `Real.volume_Ico`, `measurableSet_Ico`, `measurable_fract`, `measurable_fst`, `measurable_pi_apply`, `measurable_pi_iff`, `measurable_snd`
- Mathlib.Order (15): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.eventually_pure`, `Filter.inter_mem`, `Filter.mp_mem`, `Filter.tendsto_congr'`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_of_lt`, `le_of_not_gt`, `lt_irrefl`, `lt_of_not_ge`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.prodMk`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_fst`, `continuous_snd`, `continuous_subtype_val`, `isOpen_lt`, `self_mem_nhdsWithin`, `tendsto_nhds_limUnder`

The proof also uses 398 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
