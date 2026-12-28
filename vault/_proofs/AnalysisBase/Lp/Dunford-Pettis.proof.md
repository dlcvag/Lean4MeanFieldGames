---
note: "Dunford-Pettis"
lean_digest: "sha256:9701da6bcbff61dac68df80b0b2f5a47b65a8ebac963e68957542f02f119e95b"
---

<!-- generated:start -->
# Proof of The Dunford–Pettis theorem

The record of the Lean proof of [[Dunford-Pettis]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_subseq_weakL1_tendsto`, in `AnalysisBase.Lp.DunfordPettis`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Unif-Integrable]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Mathlib-Uniform-Integrable]]

## Theorems used in the proof

- [[Eberlein-Smulian-Sequential]]
- [[Milman-Pettis]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_nonneg`, `add_zero`, `div_pos`, `half_pos`, `map_sub`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `one_mul`, `one_ne_zero`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (9): `ContinuousLinearMap.le_opNorm`, `Filter.Tendsto.norm`, `NormedSpace.norm_le_dual_bound`, `dist_eq_norm`, `isBounded_iff_forall_norm_le`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (10): `ENNReal.ofReal_add`, `ENNReal.ofReal_le_coe`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofReal`, `NNReal.abs_eq`, `NNReal.coe_nonneg`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.le_induction`, `Set.range_comp_subset_range`
- Mathlib.MeasureTheory (33): `ContinuousLinearMap.coeFn_holder`, `ContinuousLinearMap.lpPairing_eq_integral`, `MeasurableSet.compl`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.indicator₀`, `MeasureTheory.AEStronglyMeasurable.nnnorm`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.coeFn_toL1`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_le_norm_of_ae_le`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.mono`, `MeasureTheory.NullMeasurableSet.compl`, `MeasureTheory.UniformIntegrable.spec`, `MeasureTheory.ae_eq_rfl`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eLpNorm_indicator_le`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.memLp_indicator_const`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `aemeasurable_const`, `nullMeasurableSet_le`
- Mathlib.Order (29): `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.sub`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `Set.mem_compl`, `StrictMono.comp`, `StrictMono.id_le`, `le_of_lt`, `le_refl`, `le_rfl`, `lt_of_not_ge`, `strictMono_id`, `strictMono_nat_of_lt_succ`
- Mathlib.Topology (14): `Bornology.IsBounded.subset`, `Continuous.tendsto`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.dist`, `Filter.Tendsto.sub`, `Metric.cauchySeq_iff`, `Metric.tendsto_atTop`, `cauchySeq_tendsto_of_complete`, `dist_self`, `dist_triangle`, `gt_mem_nhds`, `le_of_tendsto`, `tendsto_const_nhds`

The proof also uses 392 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
