---
note: "Porretta-Reorganized-Cross-Identity"
lean_digest: "sha256:0fa6f40eacc39d2e8e82c7b7840cd45cded3a7ca151b979c62306a4d8ec90206"
---

<!-- generated:start -->
# Proof of Reorganized Porretta cross-identity

The record of the Lean proof of [[Porretta-Reorganized-Cross-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Weak.porretta_reorganized_cross_identity`, in `MFG.Weak.CrossEstimates`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_apply`, `add_zero`, `mul_comm`, `neg_eq_zero`, `neg_mul`, `one_ne_zero`, `one_smul`, `smul_apply`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_neg_eq_add`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (44): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv_one`, `ContDiff.continuous_fderiv`, `ContDiff.deriv'`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sub`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.fun_mul`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul`, `HasDerivAt.neg`, `HasDerivAt.prodMk`, `HasDerivAt.sub_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `contDiff_const`, `contDiff_id`, `contDiff_snd`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `ENNReal.one_lt_top`
- Mathlib.Data (16): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.preimage_univ`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.measure_preimage`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (41): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.preimage`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`, `measure_Ioc_lt_top`
- Mathlib.Order (11): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.left_mem_Icc`, `Set.mem_Ioc`, `le_max_right`, `le_refl`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.finInsertNth`, `Continuous.fun_neg`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `continuous_add`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_mul`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 467 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
