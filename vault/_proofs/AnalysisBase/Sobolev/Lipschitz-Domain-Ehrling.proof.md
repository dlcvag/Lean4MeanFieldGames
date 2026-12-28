---
note: "Lipschitz-Domain-Ehrling"
lean_digest: "sha256:d993e57c0d480423dbc634cb81c05d356c2104a639b018c80011c13126e8c91e"
---

<!-- generated:start -->
# Proof of Ehrling's inequality and an equivalent norm on a bounded connected Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Ehrling]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`
- `AnalysisBase.Sobolev.exists_enorm_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzPoincare`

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
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Ehrling-Lemma-Compact-Operator]]
- [[Lipschitz-Domain-Compact-Embedding-Linfty]]
- [[Lipschitz-Domain-Morrey]]
- [[Lipschitz-Domain-Rellich]]
- [[Lyapunov-Inequality]]
- [[Sobolev-Embedding-Lq-Lipschitz-Domain]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (49): `Mathlib.Meta.Positivity.div_nonneg_of_pos_of_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_eq_zero`, `abs_nonneg`, `add_le_add`, `div_le_iff₀`, `div_lt_one`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `div_zero`, `inv_inv`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_one`, `le_add_self`, `le_div_iff₀`, `le_self_add`, `map_sub`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_eq_zero`, `mul_le_mul'`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `one_div`, `one_div_le_one_div_of_le`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_eq_mul`, `smul_zero`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_zero`, `tsub_eq_zero_of_le`, `tsub_le_iff_right`, `zero_add`, `zero_le`, `zero_lt_one`, `zero_ne_one`
- Mathlib.Analysis (24): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_add`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_eq_top_iff`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `Filter.Tendsto.norm`, `IsCompactOperator.image_subset_compact_of_bounded`, `Real.norm_of_nonneg`, `dist_eq_norm`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_inv`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_le`, `norm_zero`, `ofReal_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `toReal_enorm`
- Mathlib.Basic (30): `ENNReal.add_ne_top`, `ENNReal.inv_le_one`, `ENNReal.inv_lt_inv`, `ENNReal.inv_mul_cancel`, `ENNReal.inv_ne_top`, `ENNReal.inv_ne_zero`, `ENNReal.inv_pos`, `ENNReal.inv_top`, `ENNReal.inv_zero`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_ne_top`, `ENNReal.mul_pos`, `ENNReal.natCast_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_add_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.sub_lt_of_lt_add`, `ENNReal.toReal_inv`, `ENNReal.toReal_lt_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `ENNReal.toReal_top`
- Mathlib.Data (7): `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.inter_subset_right`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Function.sometimes_spec`
- Mathlib.MeasureTheory (50): `Bornology.IsBounded.measure_lt_top`, `IsOpen.measure_pos`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.ae_neBot`, `MeasureTheory.ae_restrict_biUnion_iff`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.average_congr`, `MeasureTheory.average_eq`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_norm_eq_lintegral_enorm`, `MeasureTheory.integral_sub_average`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_ne_top`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_const`, `measurableSet_ball`
- Mathlib.Order (33): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.refl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `StrictMono.id_le`, `exists_between`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `ne_top_of_le_ne_top`
- Mathlib.Topology (28): `Continuous.comp`, `Continuous.tendsto`, `Filter.Tendsto.cauchySeq`, `IsClosed.mem_of_tendsto`, `IsCompact.tendsto_subseq`, `IsConnected.isPreconnected`, `IsConnected.nonempty`, `IsLocallyConstant.apply_eq_of_preconnectedSpace`, `IsLocallyConstant.iff_exists_open`, `IsOpen.inter`, `IsOpen.preimage`, `Metric.ball_mem_nhds`, `Metric.cauchySeq_iff'`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball_self`, `Metric.tendsto_atTop`, `Subtype.preconnectedSpace`, `TopologicalSpace.Opens.isOpen`, `TopologicalSpace.countable_cover_nhdsWithin`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_subtype_val`, `dist_triangle_right`, `isClosed_eq`, `mem_nhdsWithin_of_mem_nhds`, `squeeze_zero`, `tendsto_nhds_unique`
- TauCeti.Analysis (7): `TauCeti.W1p.gradient_add_const`, `TauCeti.W1p.gradient_ofExponentLE_ae`, `TauCeti.W1p.norm_le_norm_value_add_norm_gradient`, `TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset`, `TauCeti.W1p.valueL_apply`, `TauCeti.W1p.value_add_const_ae`, `TauCeti.W1p.value_ofExponentLE_ae`

The proof also uses 540 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
