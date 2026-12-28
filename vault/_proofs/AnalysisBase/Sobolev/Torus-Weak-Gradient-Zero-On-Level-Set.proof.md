---
note: "Torus-Weak-Gradient-Zero-On-Level-Set"
lean_digest: "sha256:80f7d6a0750668ef5e132cf00784a2b0568ee47c1db74719ae967c0ac608bf27"
---

<!-- generated:start -->
# Proof of Torus weak derivatives vanish on every level set

The record of the Lean proof of [[Torus-Weak-Gradient-Zero-On-Level-Set]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set`, in `AnalysisBase.Sobolev.TorusChainRule`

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
- [[Torus-Weak-Gradient-Zero-On-Zero-Set]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Pi.sub_apply`, `add_apply`, `add_zero`, `map_sub`, `mul_one`, `neg_eq_zero`, `one_smul`, `smul_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_apply`
- Mathlib.Analysis (25): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `PiLp.ext`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_const`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (16): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (41): `AddCircle.measurePreserving_mk`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.AEEqFun.coeFn_zero_eq`, `MeasureTheory.Integrable.congr`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurable_subtype_coe`
- Mathlib.Order (10): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `le_top`
- Mathlib.Topology (15): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 399 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
