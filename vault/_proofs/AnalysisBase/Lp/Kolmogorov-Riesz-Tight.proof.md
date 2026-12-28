---
note: "Kolmogorov-Riesz-Tight"
lean_digest: "sha256:dde19a5ed907a058593655778bcb1e3028ef328eddd050e00f33fa4938ac9be3"
---

<!-- generated:start -->
# Proof of Kolmogorov–Riesz Compactness Under Tightness for $1 \le p \le \infty$

The record of the Lean proof of [[Kolmogorov-Riesz-Tight]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.kolmogorov_riesz_tight`, in `AnalysisBase.Lp.KolmogorovRieszCorollaries`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Uniform-Lp-Tails]]

## Theorems used in the proof

- [[Kolmogorov-Riesz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Int.floor_le`, `Int.floor_mono`, `Int.lt_floor_add_one`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_div`, `abs_le`, `abs_mul`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_lt_iff`, `add_le_add`, `add_pos'`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_iff₀`, `div_lt_one`, `div_pos`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_pos`, `pow_one`, `sub_add_sub_cancel'`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (17): `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.opNNNorm_lsmul`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_lsmul`, `MeasureTheory.enorm_convolution_le`, `Real.enorm_eq_ofReal_abs`, `dist_eq_norm`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `norm_neg`
- Mathlib.Basic (13): `ENNReal.HolderConjugate.inv_one_sub_inv'`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `Set.Finite.to_subtype`, `Set.toFinite`, `eq_or_ne`
- Mathlib.Data (9): `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.exists_finset_coe`, `Set.Finite.image`, `Set.Finite.pi`, `Set.Finite.subset`, `Set.mem_iUnion₂`, `Set.mem_univ`, `Set.piecewise_same`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (50): `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `Continuous.memLp_of_hasCompactSupport`, `Measurable.abs`, `Measurable.comp`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.sub`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.ae_ae_comm`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.sub`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_bound`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.eLpNorm_sub_le`, `MeasureTheory.eLpNorm_top_piecewise`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.norm_integral_le_of_norm_le`, `measurableSet_closedBall`, `measurableSet_le`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans`, `Set.compl_subset_compl`, `Set.finite_Icc`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_le`
- Mathlib.Topology (10): `Bornology.IsBounded.subset_closedBall`, `Continuous.sub`, `IsClosed.isComplete`, `IsCompact.totallyBounded`, `Metric.closedBall_subset_closedBall`, `Metric.mem_ball`, `Metric.totallyBounded_iff`, `TotallyBounded.closure`, `isClosed_closure`, `isCompact_iff_totallyBounded_isComplete`

The proof also uses 417 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
