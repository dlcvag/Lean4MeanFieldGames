---
note: "L1-Not-Reflexive"
lean_digest: "sha256:ca1c14e48514806bd87e5afaeaa5838b96bc50d8441cdc41160c38df2a73debe"
---

<!-- generated:start -->
# Proof of Non-Reflexivity of $L^1(\Omega)$

The record of the Lean proof of [[L1-Not-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.not_reflexive_l1_open`, in `AnalysisBase.Lp.L1NotReflexive`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Eberlein-Smulian-Sequential]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Pi.smul_apply`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_pos`, `div_le_div_of_nonneg_left`, `div_le_iff₀`, `div_le_self`, `div_one`, `div_pos`, `exists_nat_gt`, `inv_mul_cancel₀`, `inv_pos`, `mul_comm`, `mul_inv_cancel₀`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `smul_eq_mul`, `smul_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (7): `Real.norm_eq_abs`, `Real.rpow_one`, `finrank_euclideanSpace_fin`, `isBounded_iff_forall_norm_le`, `norm_indicator_le_norm_self`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (2): `ENNReal.toReal_one`, `ENNReal.toReal_pos`
- Mathlib.Data (5): `Nat.cast_add_one_pos`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_singleton`, `Set.inter_eq_left`
- Mathlib.LinearAlgebra (1): `Module.nontrivial_of_finrank_pos`
- Mathlib.MeasureTheory (28): `MeasurableSet.compl`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.norm`, `MeasureTheory.L1.integrable_coeFn`, `MeasureTheory.L1.norm_eq_integral_norm`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.norm_indicatorConstLp`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_le_integral`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Metric.measure_ball_pos`, `Set.Countable.ae_notMem`, `measurableSet_ball`
- Mathlib.Order (12): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `StrictMono.id_le`
- Mathlib.Topology (5): `Metric.ball_subset_ball`, `Metric.isOpen_iff`, `dist_pos`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 304 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
