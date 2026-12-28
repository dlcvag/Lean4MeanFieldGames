---
note: "Stationary-MFG-Unique-Grad-And-Value-Mod-Const"
lean_digest: "sha256:270394c9cc7e8ca1ca35d3757a6ae5eab43f7dac43eb274a902076b9878abf69"
---

<!-- generated:start -->
# Proof of Full uniqueness for the stationary MFG system modulo constants

The record of the Lean proof of [[Stationary-MFG-Unique-Grad-And-Value-Mod-Const]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_mfg_unique_grad_and_u_mod_const`, in `MFG.Uniqueness.StationaryValue`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Bregman-Lasry-Lions-Identity]]
- [[Bregman-Lasry-Lions-Nonnegativity]]
- [[Stationary-Lasry-Lions-Pairing]]
- [[Stationary-MFG-Unique-Density]]
- [[Stationary-Ergodic-HJB-Unique-Lambda]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero`, `Finset.sum_ite_eq`, `Int.floor_le`, `Int.lt_floor_add_one`, `Pi.single_apply`, `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_lt_one`, `div_pos`, `map_sum`, `mul_ite`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_le_two`, `one_ne_zero`, `one_pos`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`, `zero_apply`
- Mathlib.Analysis (13): `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `Continuous.clm_apply`, `PiLp.continuous_ofLp`, `PiLp.continuous_toLp`, `PiLp.ext`, `WithLp.ofLp_sum`, `fderiv_comp_add_right`, `fderiv_fun_sub`, `is_const_of_fderiv_eq_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (7): `Int.cast_neg`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_univ`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (13): `Continuous.locallyIntegrable`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.measure_mono_null`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (9): `Filter.Tendsto.comp`, `Filter.tendsto_add_atTop_nat`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`
- Mathlib.Topology (21): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.neg`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.sub_apply`, `Filter.Tendsto.add`, `IsOpen.inter`, `IsOpen.preimage`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_lt`, `isOpen_set_pi`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_pi_nhds`

The proof also uses 354 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
