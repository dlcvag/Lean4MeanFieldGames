---
note: "AG-Relaxed-Closedness"
lean_digest: "sha256:cc6a31197e8ffd615a92b446f65dde64f15a623730c2d7065dbfcdadc2bdd7f4"
---

<!-- generated:start -->
# Proof of Limits of sequences with bounded energy (Lemma 5.1)

The record of the Lean proof of [[AG-Relaxed-Closedness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.relaxed_closedness`, in `Papers.AshrafyanGomes2026.RelaxedClosedness`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Variation]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-B]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]
- [[AG-TD2-Weak-Star]]
- [[AG-W11-Convergence]]

### Used only in the proof

- [[Notation]]
- [[AG-TD2-Density]]
- [[AG-Class-A]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[AG-Energy-Reading]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `Fin.sum_univ_two`, `Finset.sum_congr`, `Function.support_mul_subset_right`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_le_of_sq_le_sq`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub_comm`, `abs_sub_le`, `add_nonneg`, `add_zero`, `div_mul_cancel₀`, `div_pos`, `inv_pos_of_pos`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_sub`, `neg_eq_zero`, `neg_mul`, `one_div`, `one_mul`, `sq_abs`, `sq_nonneg`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sum_apply`, `zero_add`
- Mathlib.Analysis (28): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `EuclideanSpace.norm_sq_eq`, `HasCompactSupport.fderiv_apply`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `Real.pi_pos`, `UniformContinuous.exists_contDiff_dist_le`, `abs_norm`, `contDiff_const`, `contDiff_infty_iff_fderiv`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `norm_innerSL_le`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (9): `ENNReal.mul_lt_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.toReal_nonneg`
- Mathlib.Data (13): `Matrix.cons_val_fin_one`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.image_mono`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_image_of_mem`, `Set.mem_range_self`, `Set.mem_union`, `Set.subset_inter`, `Set.union_subset`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (29): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `IsOpen.measurableSet`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp`, `MeasureTheory.VectorMeasure.integral_finsetSum_cbm`, `MeasureTheory.VectorMeasure.integral_fun_sub`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (25): `ENNReal.liminf_const_mul_of_ne_top`, `Eq.le`, `Filter.Eventually.exists`, `Filter.Eventually.frequently`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.isBounded_ge_of_bot`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_le_liminf`, `Filter.liminf_le_of_frequently_le'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `iSup_le`, `le_iSup_of_le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `not_le`
- Mathlib.Topology (46): `Continuous.comp'`, `Continuous.fun_smul`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.uniformContinuous_of_tendsto_cocompact`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.injective`, `ContinuousLinearMap.ext`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.liminf_eq`, `Filter.Tendsto.neg`, `HasCompactSupport.add`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.isCompact`, `HasCompactSupport.is_zero_at_infty`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.smul_right`, `HasCompactSupport.sub`, `Homeomorph.isOpenMap`, `Iio_mem_nhds`, `IsClosed.union`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.mem_nhdsSet`, `Metric.tendsto_atTop`, `Real.dist_eq`, `closure_minimal`, `closure_mono`, `continuous_add`, `continuous_const`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isClosed_tsupport`, `squeeze_zero`, `subset_closure`, `tendsto_nhds_unique`, `tsupport_comp_subset_preimage`, `tsupport_mul_subset_left`

The proof also uses 521 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
