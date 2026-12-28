---
note: "Fokker-Planck-Entropy-Dissipation"
lean_digest: "sha256:b0d2d1be459e3a5ae52f2ac3ad819680779542b0e40860962816f8a51c73e982"
---

<!-- generated:start -->
# Proof of Entropy dissipation identities for the Fokker–Planck equation

The record of the Lean proof of [[Fokker-Planck-Entropy-Dissipation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation`, in `PDEBase.FokkerPlanck.EntropyDissipation`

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
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Box-Gauss-Green]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Real.ringHom_apply`, `add_apply`, `add_zero`, `conj_trivial`, `eq_sub_of_add_eq`, `half_pos`, `mul_comm`, `mul_one`, `mul_sub`, `neg_eq_zero`, `one_mul`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (66): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_deriv_of_isOpen`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.deriv_of_isOpen`, `ContDiffOn.differentiableOn`, `ContDiffOn.of_le`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.differentiableAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.comp_hasDerivWithinAt`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `HasStrictDerivAt.hasDerivAt`, `PiLp.continuousLinearEquiv_symm_apply`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `RCLike.inner_apply`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `UnitAddTorus.integral_preimage`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_deriv`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `toDual_gradient`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (10): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Finset.mem_univ`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (32): `Bornology.IsBounded.measure_lt_top`, `Continuous.integral_hasStrictDerivAt`, `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.norm_setIntegral_le_of_norm_le_const`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_congr_set`, `MeasureTheory.setIntegral_const`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `eq_or_lt_of_le`, `le_max_left`, `le_rfl`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_right`, `min_le_left`, `sup_of_le_right`
- Mathlib.Topology (30): `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.single_apply`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `Icc_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.continuousOn_iff`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `dist_self`, `isCompact_univ_pi`, `isOpen_Ioi`

The proof also uses 444 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
