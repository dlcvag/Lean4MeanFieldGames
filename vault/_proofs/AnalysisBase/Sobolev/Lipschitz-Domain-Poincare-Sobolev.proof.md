---
note: "Lipschitz-Domain-Poincare-Sobolev"
lean_digest: "sha256:45762cf11bb64023f956a9fda421035bf8a4734e790c3507e93ea23db4205577"
---

<!-- generated:start -->
# Proof of Poincaré–Sobolev inequalities on a bounded connected Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Poincare-Sobolev]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`
- `AnalysisBase.Sobolev.exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`
- `AnalysisBase.Sobolev.exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`
- `AnalysisBase.Sobolev.exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Lipschitz-Domain-Morrey]]
- [[Lipschitz-Domain-Rellich]]
- [[Sobolev-Embedding-Lq-Lipschitz-Domain]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Mathlib.Meta.Positivity.div_nonneg_of_pos_of_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_eq_zero`, `abs_nonneg`, `add_le_add`, `div_lt_one`, `div_pos`, `div_zero`, `inv_mul_cancel₀`, `inv_nonneg`, `le_div_iff₀`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_eq_zero`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `one_div`, `one_div_le_one_div_of_le`, `one_pos`, `smul_eq_mul`, `smul_zero`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `two_mul`, `zero_ne_one`, `zero_sub`
- Mathlib.Analysis (21): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.rpow_pos_of_nonneg`, `Filter.Tendsto.norm`, `IsCompactOperator.image_subset_compact_of_bounded`, `dist_eq_norm`, `dist_zero_right`, `enorm_neg`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_inv`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_le`, `norm_zero`, `ofReal_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (20): `ENNReal.add_ne_top`, `ENNReal.inv_ne_top`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_ne_top`, `ENNReal.mul_pos`, `ENNReal.natCast_ne_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `ENNReal.toReal_top`, `ENNReal.top_mul`
- Mathlib.Data (7): `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.inter_subset_right`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Function.sometimes_spec`
- Mathlib.MeasureTheory (52): `Bornology.IsBounded.measure_lt_top`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_apply'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.ae_neBot`, `MeasureTheory.ae_restrict_biUnion_iff`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.average_congr`, `MeasureTheory.eLpNormEssSup_const`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_norm_eq_lintegral_enorm`, `MeasureTheory.integral_sub_average`, `MeasureTheory.meas_eLpNormEssSup_lt`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.mul_meas_ge_le_pow_eLpNorm'`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_const`, `measurableSet_ball`
- Mathlib.Order (25): `Eq.ge`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `StrictMono.id_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_top`, `le_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_top_of_le_ne_top`, `top_le_iff`
- Mathlib.Topology (28): `Continuous.comp`, `Continuous.tendsto`, `Filter.Tendsto.cauchySeq`, `IsClosed.mem_of_tendsto`, `IsCompact.tendsto_subseq`, `IsConnected.isPreconnected`, `IsConnected.nonempty`, `IsLocallyConstant.apply_eq_of_preconnectedSpace`, `IsLocallyConstant.iff_exists_open`, `IsOpen.inter`, `IsOpen.preimage`, `Metric.ball_mem_nhds`, `Metric.cauchySeq_iff'`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball_self`, `Metric.tendsto_atTop`, `Subtype.preconnectedSpace`, `TopologicalSpace.Opens.isOpen`, `TopologicalSpace.countable_cover_nhdsWithin`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_subtype_val`, `dist_triangle_right`, `isClosed_eq`, `mem_nhdsWithin_of_mem_nhds`, `squeeze_zero`, `tendsto_nhds_unique`
- TauCeti.Analysis (7): `TauCeti.W1p.gradient_add_const`, `TauCeti.W1p.gradient_ofExponentLE_ae`, `TauCeti.W1p.norm_le_norm_value_add_norm_gradient`, `TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset`, `TauCeti.W1p.valueL_apply`, `TauCeti.W1p.value_add_const_ae`, `TauCeti.W1p.value_ofExponentLE_ae`

The proof also uses 486 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
