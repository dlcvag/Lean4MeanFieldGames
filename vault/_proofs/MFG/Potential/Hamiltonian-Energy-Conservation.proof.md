---
note: "Hamiltonian-Energy-Conservation"
lean_digest: "sha256:f56a97333de2cc4eb25140e685750bd361218c34a169ab842e062be87a5b045c"
---

<!-- generated:start -->
# Proof of Conservation of Hamiltonian energy for potential mean-field games

The record of the Lean proof of [[Hamiltonian-Energy-Conservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.hamiltonian_energy_conservation`, in `MFG.Potential.EnergyConservation`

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

- Mathlib.Algebra (20): `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_lt`, `add_apply`, `add_zero`, `map_sum`, `mul_assoc`, `mul_comm`, `mul_neg`, `neg_eq_zero`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (51): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.isSymmSndFDerivAt`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.mul`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasDerivAt.sum`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `OrthonormalBasis.sum_repr`, `PiLp.ext`, `contDiff_const`, `contDiff_id`, `contDiff_infty_iff_deriv`, `contDiff_infty_iff_fderiv`, `contDiff_pi`, `contDiff_snd`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasDerivAt_pi`, `hasFDerivAt_const`, `hasFDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (15): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (27): `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`
- Mathlib.Order (7): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `le_of_not_gt`
- Mathlib.Topology (18): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.mul`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 391 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
