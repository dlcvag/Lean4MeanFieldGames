---
note: "Fokker-Planck-Log-Entropy-Dissipation"
lean_digest: "sha256:275e2700b4fb5695fd4409cdefa440a0038b2d241eed124db9d1f78fa9519dd0"
---

<!-- generated:start -->
# Proof of Logarithmic and inverse entropy dissipation inequalities for Fokker–Planck

The record of the Lean proof of [[Fokker-Planck-Log-Entropy-Dissipation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_log_entropy_dissipation`, in `PDEBase.FokkerPlanck.EntropyDissipation`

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

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_eq_single`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `add_zero`, `conj_trivial`, `div_eq_inv_mul`, `div_one`, `div_pos`, `even_two_mul`, `inv_pos_of_pos`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_ne_zero`, `pow_pos`, `smul_apply`, `sq_abs`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (48): `ContDiff.clm_apply`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.div`, `ContDiffOn.mono`, `ContDiffOn.mul`, `Continuous.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_sq_eq`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.add`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.inv`, `HasDerivAt.mul`, `HasDerivAt.neg`, `HasFDerivAt.fderiv`, `PiLp.inner_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `RCLike.inner_apply`, `Real.contDiffOn_log`, `Real.continuous_sqrt`, `Real.deriv_log`, `Real.deriv_log'`, `Real.differentiableAt_log`, `Real.hasDerivAt_log`, `Real.norm_eq_abs`, `Real.sqrt_sq`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_inv`, `hasDerivAt_pow`, `norm_nonneg`, `real_inner_le_norm`, `toDual_gradient`
- Mathlib.Data (3): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (10): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_sub`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `Set.Ioc_subset_Icc_self`, `Set.mem_compl_singleton_iff`, `le_of_lt`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.div`, `Continuous.inv₀`, `Continuous.mul`, `Continuous.neg`, `Continuous.pow`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `Ioi_mem_nhds`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`

The proof also uses 466 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
