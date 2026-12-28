---
note: "Torus-Sobolev-Graph-Characterization"
lean_digest: "sha256:b8843dac9084ec89ef695e695306cfe4f96a2acd54cff94997eceea6362aed0d"
---

<!-- generated:start -->
# Proof of Graph characterization of the torus Sobolev space

The record of the Lean proof of [[Torus-Sobolev-Graph-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.mem_weakGradientGraph_iff`, in `AnalysisBase.Sobolev.Torus`
- `AnalysisBase.Sobolev.Torus.hasWeakDeriv`, in `AnalysisBase.Sobolev.Torus`
- `AnalysisBase.Sobolev.Torus.value_injective`, in `AnalysisBase.Sobolev.Torus`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]
- [[Torus-Weak-Derivative]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Int.cast_abs`, `Int.one_le_abs`, `LinearMap.mem_ker`, `Submodule.mem_iInf`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_sub_cancel_right`, `add_zero`, `eq_neg_iff_add_eq_zero`, `eq_neg_of_add_eq_zero_left`, `mul_comm`, `mul_one`, `mul_sub`, `neg_eq_zero`, `one_smul`, `pow_one`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (19): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearMap.flip_apply`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `fderiv_comp_add_right`
- Mathlib.Basic (3): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_one`, `isEmpty_or_nonempty`
- Mathlib.Data (15): `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.mem_pi`, `Set.mem_univ`, `Set.pi.eq_1`, `zsmul_eq_mul`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (43): `AddCircle.measurePreserving_mk`, `Continuous.measurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousLinearMap.lpPairing_eq_integral`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`
- Mathlib.Order (17): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEqSet.symm`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.mem_Ioo`, `le_of_not_gt`, `le_refl`, `le_top`, `le_trans`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (24): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `Equiv.tsum_eq`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsOpen.mem_nhds`, `continuous_abs`, `continuous_apply`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `tsum_congr`, `tsum_eq_single`

The proof also uses 498 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
