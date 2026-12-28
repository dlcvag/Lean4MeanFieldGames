---
note: "Bounded-Weak-Gradient-Lipschitz"
lean_digest: "sha256:6dec6cf294cc8c0c8c3ced35a21f3a92b75a809f8f4fbcd47d7e23d407747fe8"
---

<!-- generated:start -->
# Proof of Functions with essentially bounded weak gradient have a Lipschitz representative

The record of the Lean proof of [[Bounded-Weak-Gradient-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.bounded_weak_gradient_lipschitz`, in `AnalysisBase.Sobolev.LipschitzWeak`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_mul`, `Function.mem_support`, `Function.notMem_support`, `Pi.single_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `div_lt_div_iff₀`, `div_one`, `div_pos`, `map_sum`, `mul_assoc`, `mul_ite`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `neg_apply`, `neg_neg`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `right_ne_zero_of_mul`, `smul_eq_mul`, `zero_sub`
- Mathlib.Analysis (41): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.sub`, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.opNorm_le_bound`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `MeasureTheory.convolution_flip`, `MeasureTheory.convolution_precompR_apply`, `PiLp.ext`, `PiLp.inner_apply`, `Real.norm_of_nonneg`, `WithLp.ofLp_sum`, `coe_nnnorm`, `contDiff_const`, `contDiff_id`, `dist_eq_norm`, `hasFDerivAt_const`, `hasFDerivAt_id`, `lipschitzWith_of_nnnorm_fderiv_le`, `mem_ball_zero_iff`, `norm_inner_le_norm`, `norm_mul`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (2): `NNReal.coe_le_coe`, `NNReal.coe_nonneg`
- Mathlib.Data (4): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`
- Mathlib.MeasureTheory (17): `ContinuousLinearMap.integrable_comp`, `IsClosed.measurableSet`, `MeasureTheory.Integrable.comp_sub_left`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.norm_integral_le_of_norm_le`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_of_eq`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (20): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.sub`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.map_smul`, `Filter.Tendsto.dist`, `IsCompact.of_isClosed_subset`, `LipschitzOnWith.extend_real`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.dist_le_mul`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall`, `closure_minimal`, `continuous_const`, `continuous_id`, `isClosed_tsupport`, `le_of_tendsto`, `subset_tsupport`

The proof also uses 393 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
