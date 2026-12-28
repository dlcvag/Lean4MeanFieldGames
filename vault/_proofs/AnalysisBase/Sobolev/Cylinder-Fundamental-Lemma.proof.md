---
note: "Cylinder-Fundamental-Lemma"
lean_digest: "sha256:fa6932720391bd7b6957d8b861713e38a4ec020ee907df4c5253840fb0ce44f1"
---

<!-- generated:start -->
# Proof of Fundamental lemma on the cylinder

The record of the Lean proof of [[Cylinder-Fundamental-Lemma]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Cylinder.ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`, in `AnalysisBase.Sobolev.Cylinder`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Function.mem_support`, `Int.cast_abs`, `Int.one_le_abs`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_sub_cancel_right`, `add_zero`, `mul_comm`, `mul_one`, `mul_sub`, `neg_eq_zero`, `one_smul`, `pow_one`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (19): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContinuousLinearEquiv.contDiff`, `HasCompactSupport.exists_bound_of_continuous`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `isEmpty_or_nonempty`
- Mathlib.Data (16): `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.mem_pi`, `Set.mem_univ`, `Set.pi.eq_1`, `Set.univ_prod_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (58): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousLinearMap.memLp_of_bilin`, `IsOpen.measurableSet`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.univ`, `MeasurableSet.univ_pi'`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.Measure.restrict_prod_eq_prod_univ`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_iUnion`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `generateFrom_prod`, `isPiSystem_prod`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (16): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `Set.mem_Ioo`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_irrefl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (24): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.sub`, `Equiv.tsum_eq`, `IsCompact.exists_isMinOn`, `IsOpen.mem_nhds`, `continuous_abs`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `subset_tsupport`, `tsum_congr`, `tsum_eq_single`, `tsum_zero`

The proof also uses 501 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
