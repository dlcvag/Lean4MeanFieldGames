---
note: "Torus-Difference-Quotient-Criterion"
lean_digest: "sha256:40f1b0818b3248696a7cf2aa8ebb19374a70a24c7fcd3a59f75aff3036db7b7c"
---

<!-- generated:start -->
# Proof of Difference-quotient criterion for the torus Sobolev space

The record of the Lean proof of [[Torus-Difference-Quotient-Criterion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_differenceQuotient_criterion`, in `AnalysisBase.Sobolev.TorusDifferenceQuotients`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Strong-Dual]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Linfty-Weak-Star-Compactness]]
- [[Lp-Weak-Sequential-Compactness]]
- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Weak-Derivative-Haar-Converse]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Pi.smul_apply`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_inv`, `abs_le`, `abs_ne_zero`, `abs_neg`, `abs_nonneg`, `abs_pos`, `add_le_add`, `add_neg_cancel_right`, `add_right_comm`, `add_zero`, `div_eq_inv_mul`, `div_le_iff₀`, `div_one`, `eq_neg_of_add_eq_zero_left`, `inv_mul_cancel_left₀`, `inv_nonneg`, `inv_pos`, `inv_zero`, `le_abs_self`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_sub`, `neg_abs_le`, `neg_add_cancel`, `neg_eq_zero`, `neg_ne_zero`, `neg_smul`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (44): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearMap.flip_apply`, `ContinuousLinearMap.le_opNorm`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `DifferentiableAt.hasFDerivAt`, `Filter.Tendsto.norm`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_zero`, `contDiff_const`, `contDiff_id`, `convex_uIcc`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `exists_dual_vector`, `fderiv_comp_add_right`, `hasDerivAt_id`, `hasDerivAt_id'`, `norm_add_le`, `norm_div`, `norm_mul`, `norm_ne_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_zero`
- Mathlib.Basic (5): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofReal`, `eq_or_ne`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `zsmul_eq_mul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (38): `Continuous.measurable`, `ContinuousLinearMap.lpPairing_eq_integral`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.div_const`, `MeasurableEquiv.measurable`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_le_of_ae_bound`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_le_lpNorm_exponent_top`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.isSeparable_of_sigmaFinite`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_of_norm_le`, `measurable_subtype_coe`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.left_mem_uIcc`, `Set.mem_uIcc`, `Set.right_mem_uIcc`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_top`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (28): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `Homeomorph.isOpenQuotientMap`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `Metric.isBounded_range_iff`, `Metric.tendsto_atTop`, `QuotientAddGroup.isOpenQuotientMap_mk`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`, `le_of_tendsto`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_unique`

The proof also uses 511 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
