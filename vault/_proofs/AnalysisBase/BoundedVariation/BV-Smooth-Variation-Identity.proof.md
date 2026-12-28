---
note: "BV-Smooth-Variation-Identity"
lean_digest: "sha256:0cacef6c4a57aa2bbc3f2dc423d31861c6f22de3518b2b804ccf076085316242"
---

<!-- generated:start -->
# Proof of The variation of a C1 function

The record of the Lean proof of [[BV-Smooth-Variation-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_eq_lintegral_fderiv`, in `AnalysisBase.BoundedVariation.SmoothVariation`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `Right.add_pos_of_nonneg_of_pos`, `abs_inv`, `abs_of_nonneg`, `abs_of_pos`, `add_pos_of_nonneg_of_pos`, `div_le_iff₀`, `div_mul_eq_mul_div`, `div_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_nonneg`, `inv_pos_of_pos`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_neg`, `map_sub`, `map_sum`, `map_zero`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_le_abs`, `neg_neg`, `neg_neg_of_pos`, `one_mul`, `one_smul`, `smul_sub`, `smul_zero`, `sq_nonneg`, `sub_le_iff_le_add`, `sub_self`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (35): `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderiv_of_isOpen`, `ContDiffOn.differentiableOn`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.clm_apply`, `ContinuousOn.norm`, `DifferentiableWithinAt.differentiableAt`, `EuclideanSpace.basisFun_apply`, `HasCompactSupport.fderiv_apply`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `OrthonormalBasis.sum_repr`, `Real.norm_eq_abs`, `UniformContinuous.exists_contDiff_dist_le`, `dist_eq_norm`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `norm_le_norm_add_const_of_dist_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (3): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.toReal_nonneg`
- Mathlib.Data (10): `Nat.cast_one`, `Nat.cast_zero`, `Set.image_iUnion`, `Set.image_mono`, `Set.image_univ`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.subset_inter`, `Subtype.range_coe`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (21): `Continuous.integrable_of_hasCompactSupport`, `ContinuousOn.integrableOn_compact`, `IsCompact.measurableSet`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Integrable.sub`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_mono`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setLIntegral_iUnion_of_directed`
- Mathlib.Order (15): `Eq.trans_subset`, `Filter.Eventually.of_forall`, `LE.le.eventuallyLE`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Monotone.directed_le`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_lt`, `le_of_not_gt`, `le_top`, `lt_of_not_ge`
- Mathlib.Topology (40): `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `ContinuousOn.add`, `ContinuousOn.continuous_of_tsupport_subset`, `ContinuousOn.inv₀`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.smul`, `HasCompactSupport.comp_left`, `HasCompactSupport.mono'`, `HasCompactSupport.mul_left`, `HasCompactSupport.neg`, `HasCompactSupport.smul_left`, `HasCompactSupport.smul_right`, `HasCompactSupport.uniformContinuous_of_continuous`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.locallyCompactSpace`, `IsOpen.mem_nhds`, `IsOpen.mem_nhdsSet`, `closure_mono`, `compactCovering_subset`, `continuousOn_const`, `continuous_const`, `continuous_subtype_val`, `exists_isOpen_superset_and_isCompact_closure`, `iUnion_compactCovering`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isCompact_compactCovering`, `subset_closure`, `subset_tsupport`, `tsupport_comp_subset`, `tsupport_mul_subset_right`, `tsupport_neg`, `tsupport_smul_subset_left`, `tsupport_smul_subset_right`

The proof also uses 424 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
