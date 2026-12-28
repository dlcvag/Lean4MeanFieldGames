---
note: "Torus-Quadratic-MFG-Uniqueness"
lean_digest: "sha256:3f174d4a4b55a059897d1e833a108e7a1a1c12b65b2bb682862dcd9f975a4592"
---

<!-- generated:start -->
# Proof of Uniqueness for stationary periodic quadratic MFGs

The record of the Lean proof of [[Torus-Quadratic-MFG-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.torus_quadratic_mfg_uniqueness`, in `MFG.LinearQuadratic.TorusQuadratic`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_apply`, `add_pos`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_zero`, `map_sub`, `map_zero`, `mul_comm`, `mul_eq_zero`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_mul`, `smul_apply`, `sq_eq_zero_iff`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (54): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiff.sub`, `ContDiff.sum`, `Continuous.clm_apply`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `EuclideanSpace.basisFun_apply`, `HasDerivAt.congr_simp`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasGradientAt.gradient`, `InnerProductSpace.toDual_apply_apply`, `LinearIsometryEquiv.contDiff`, `LinearMap.trace_eq_sum_inner`, `OrthonormalBasis.sum_inner_mul_inner`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_left`, `inner_smul_left`, `inner_sub_right`, `is_const_of_fderiv_eq_zero`, `norm_eq_zero`, `norm_sub_sq_real`, `real_inner_comm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (20): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`, `zsmul_eq_mul`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (37): `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integral_add`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.mem_Ioc`
- Mathlib.Topology (23): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `IsCompact.prod`, `IsOpen.preimage`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_set_pi`

The proof also uses 563 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
