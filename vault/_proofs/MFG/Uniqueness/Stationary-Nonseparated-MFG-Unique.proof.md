---
note: "Stationary-Nonseparated-MFG-Unique"
lean_digest: "sha256:1cf477adfdfce7cadc771ddc530bba6ad4e9b430dba4a227b84c5676d264415d"
---

<!-- generated:start -->
# Proof of Uniqueness of density and gradient for classical positive solutions of a non-separated stationary MFG system with supplied flux

The record of the Lean proof of [[Stationary-Nonseparated-MFG-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_nonseparated_mfg_unique`, in `MFG.Uniqueness.StationaryDensity`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Lasry-Lions-Monotone-Condition]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Stationary-Nonseparated-Lasry-Lions-Pairing]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Finset.sum_congr`, `Int.floor_le`, `Int.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_lt_one`, `div_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_le_two`, `one_ne_zero`, `one_pos`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (7): `ContDiff.continuous_fderiv`, `ContDiff.of_le`, `Continuous.clm_apply`, `PiLp.continuous_ofLp`, `PiLp.continuous_toLp`, `fderiv_comp_add_right`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (1): `not_and_or`
- Mathlib.Data (7): `Int.cast_neg`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_univ`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (13): `Continuous.locallyIntegrable`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.measure_mono_null`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (8): `Filter.Tendsto.comp`, `Filter.tendsto_add_atTop_nat`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`
- Mathlib.Topology (19): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.neg`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsOpen.inter`, `IsOpen.preimage`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_lt`, `isOpen_set_pi`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_pi_nhds`

The proof also uses 324 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
