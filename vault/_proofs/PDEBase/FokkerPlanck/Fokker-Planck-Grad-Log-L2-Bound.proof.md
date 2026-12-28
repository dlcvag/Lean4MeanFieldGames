---
note: "Fokker-Planck-Grad-Log-L2-Bound"
lean_digest: "sha256:19358b2e41d6eb1ede6f96cadefd803dc72488fd962fc4edb7450fe8af281e3b"
---

<!-- generated:start -->
# Proof of Integrated logarithmic gradient L^2 bound for Fokker–Planck

The record of the Lean proof of [[Fokker-Planck-Grad-Log-L2-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound`, in `PDEBase.FokkerPlanck.EntropyDissipation`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Fokker-Planck-Entropy-Dissipation]]
- [[Fokker-Planck-Log-Entropy-Dissipation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_eq_single`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `half_pos`, `mul_one`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_ne_zero`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (46): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContinuousOn.clm_apply`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `DifferentiableWithinAt.hasFDerivWithinAt`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivWithinAt.comp`, `PiLp.inner_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.continuousOn_log`, `Real.deriv_log`, `Real.differentiableAt_log`, `Real.log_le_log`, `Real.log_le_sub_one_of_pos`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `UnitAddTorus.integral_preimage`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `deriv_const'`, `deriv_id''`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_univ`, `toDual_gradient`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (5): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (25): `Bornology.IsBounded.measure_lt_top`, `Continuous.locallyIntegrable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integral_const`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.norm_setIntegral_le_of_norm_le_const`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_const`, `PiLp.volume_preserving_toLp`, `intervalIntegrable_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`
- Mathlib.Order (8): `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `Set.mem_compl_singleton_iff`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`, `sup_of_le_right`
- Mathlib.Topology (24): `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.pow`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.continuousOn_iff`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_id`, `dist_self`, `isCompact_univ_pi`

The proof also uses 445 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
