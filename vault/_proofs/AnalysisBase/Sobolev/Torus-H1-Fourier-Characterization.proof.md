---
note: "Torus-H1-Fourier-Characterization"
lean_digest: "sha256:b2408da1c7f019338607dc631d3a4db296d165744de6aa42b61e98a81c1efda8"
---

<!-- generated:start -->
# Proof of Fourier characterization of H1 on the torus

The record of the Lean proof of [[Torus-H1-Fourier-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_h1_fourier_characterization`, in `AnalysisBase.Sobolev.TorusFourier`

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
- [[Mathlib-Measure-Prod]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Fourier-Coefficient-Weak-Derivative]]
- [[Torus-Weak-Derivative-Haar-Converse]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_mul`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Real.ringHom_apply`, `add_apply`, `add_zero`, `even_two_mul`, `inv_mul_cancel₀`, `map_mul`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `one_le_two`, `one_mul`, `one_smul`, `pow_pos`, `smul_apply`, `sq_abs`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`
- Mathlib.Analysis (40): `AddCircle.volume_eq_smul_haarAddCircle`, `Complex.norm_I`, `Complex.norm_intCast`, `Complex.norm_ofNat`, `Complex.norm_of_nonneg`, `Complex.norm_real`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `LinearIsometryEquiv.apply_symm_apply`, `PiLp.ext`, `RCLike.inner_apply'`, `RCLike.re_to_real`, `Real.pi_pos`, `Real.rpow_two`, `UnitAddTorus.hasSum_prod_mFourierCoeff`, `UnitAddTorus.hasSum_sq_mFourierCoeff`, `UnitAddTorus.mFourierBasis_repr`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `inner_self_eq_norm_sq_to_K`, `memℓp_gen_iff`, `norm_mul`
- Mathlib.Basic (6): `Complex.conj_I`, `Complex.conj_ofReal`, `Complex.mul_re`, `Complex.neg_re`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofNat`
- Mathlib.Data (19): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.mem_univ`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `map_intCast`, `map_ofNat`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (41): `AddCircle.measurePreserving_mk`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.coeFn_compLp`, `ContinuousLinearMap.integral_comp_comm`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.Integrable.congr`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.L2.inner_def`, `MeasureTheory.L2.integrable_inner`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurable_subtype_coe`
- Mathlib.Order (15): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `le_of_lt`, `le_top`, `ne_of_gt`
- Mathlib.Topology (23): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `HasSum.congr_fun`, `HasSum.mul_left`, `HasSum.neg`, `HasSum.summable`, `HasSum.unique`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `Summable.mul_left`, `Summable.of_nonneg_of_le`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `hasSum_sum`, `isCompact_univ_pi`

The proof also uses 492 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
