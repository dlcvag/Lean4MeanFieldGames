---
note: "Torus-Poincare-Sharp-L2"
lean_digest: "sha256:7ecd9afcc5dd581d8bf704b3ef18cdbdb85d6b11ec1bedce4e4126c78254af59"
---

<!-- generated:start -->
# Proof of L2 Poincaré–Wirtinger bound on the unit torus

The record of the Lean proof of [[Torus-Poincare-Sharp-L2]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_poincare_sharp_l2`, in `AnalysisBase.Sobolev.TorusFourier`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Fourier-Coefficient-Weak-Derivative]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_mul`, `Int.one_le_abs`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Pi.sub_apply`, `Real.ringHom_apply`, `add_apply`, `add_zero`, `inv_mul_cancel₀`, `inv_pos_of_pos`, `le_mul_of_one_le_left`, `mul_assoc`, `mul_eq_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `one_le_two`, `one_mul`, `one_smul`, `pow_pos`, `smul_apply`, `sq_abs`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_pow`
- Mathlib.Analysis (43): `AddCircle.volume_eq_smul_haarAddCircle`, `Complex.norm_I`, `Complex.norm_intCast`, `Complex.norm_ofNat`, `Complex.norm_of_nonneg`, `Complex.norm_real`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `PiLp.ext`, `RCLike.re_to_real`, `Real.pi_pos`, `Real.sqrt_inv`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq`, `UnitAddTorus.hasSum_sq_mFourierCoeff`, `UnitAddTorus.mFourier_norm`, `UnitAddTorus.mFourier_zero`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_const`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `inner_self_eq_norm_sq_to_K`, `norm_mul`, `norm_nonneg`, `norm_zero`
- Mathlib.Basic (2): `Complex.ofReal_sub`, `ENNReal.ofReal_one`
- Mathlib.Data (17): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.mem_univ`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (54): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.coeFn_compLp`, `ContinuousLinearMap.integrable_comp`, `ContinuousLinearMap.integral_comp_comm`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.AEEqFun.coeFn_zero_eq`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.L2.inner_def`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Lp.coeFn_const`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.probReal_univ`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurable_subtype_coe`
- Mathlib.Order (17): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `le_of_lt`, `le_of_not_gt`, `le_top`, `ne_of_gt`
- Mathlib.Topology (22): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `ContinuousMap.continuous`, `ContinuousMap.norm_coe_le_norm`, `HasCompactSupport.of_compactSpace`, `HasSum.congr_fun`, `HasSum.mul_left`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `hasSum_le`, `hasSum_sum`, `isCompact_univ_pi`

The proof also uses 552 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
