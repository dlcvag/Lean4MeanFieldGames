---
note: "Zero-Boundary-Integration-By-Parts"
lean_digest: "sha256:1b4dec386be0d93b56c4620b56b2e360680274a6b63aaea59a3257d8cd4151b5"
---

<!-- generated:start -->
# Proof of Integration by parts with zero boundary values

The record of the Lean proof of [[Zero-Boundary-Integration-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule`, in `AnalysisBase.Sobolev.ZeroBoundaryParts`
- `AnalysisBase.Sobolev.integral_value_mul_lineDeriv_eq_neg_of_continuousOn_closure`, in `AnalysisBase.Sobolev.ZeroBoundaryParts`
- `AnalysisBase.Sobolev.integral_norm_gradient_sq_eq_neg_integral_value_mul_laplacian`, in `AnalysisBase.Sobolev.ZeroBoundaryParts`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Pi.sub_apply`, `map_neg`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `neg_eq_zero`, `neg_mul`, `smul_eq_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (23): `ContDiff.differentiable`, `ContDiff.lipschitzWith_of_hasCompactSupport`, `Continuous.inner`, `DifferentiableAt.lineDeriv_eq_fderiv`, `InnerProductSpace.toDual_symm_apply`, `LipschitzWith.integral_lineDeriv_mul_eq`, `Real.inner_apply`, `Real.norm_eq_abs`, `TestFunction.contDiff`, `TestFunction.hasCompactSupport`, `TestFunction.tsupport_subset`, `TestFunction.zero_on_compl`, `dist_eq_norm`, `fderiv_of_notMem_tsupport`, `inner_sub_left`, `inner_zero_left`, `norm_inner_le_norm`, `norm_lineDeriv_le_of_lipschitz`, `norm_nonneg`, `norm_smul`, `real_inner_self_eq_norm_sq`, `real_inner_smul_right`, `stronglyMeasurable_lineDeriv`
- Mathlib.Basic (2): `ENNReal.one_ne_top`, `Real.coe_toNNReal`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `LinearEquiv.finiteDimensional`
- Mathlib.MeasureTheory (22): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.coeFn_compLp'`, `MeasureTheory.AEStronglyMeasurable.inner`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.L1.integrable_coeFn`, `MeasureTheory.L1.norm_eq_integral_norm`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.ae_of_all`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_max_left`, `le_max_right`
- Mathlib.Topology (9): `Continuous.add`, `Continuous.comp`, `Continuous.congr`, `Continuous.neg`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`, `continuous_const`, `isClosed_eq`
- TauCeti.Analysis (13): `TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace`, `TauCeti.W1p.gradient_ofTestFunctionₗ`, `TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure`, `TauCeti.W1p.valueL_apply`, `TauCeti.W1p.value_ofTestFunctionₗ`, `TauCeti.Wkp.firstOrder_succ`, `TauCeti.Wkp.firstOrder_zero`, `TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient`, `TauCeti.Wkp.iteratedGradient_zero`, `TauCeti.Wkp.value_firstOrder`, `TauCeti.gradientTestFunctionLp_apply_ae`, `TauCeti.testFunctionLp_apply_ae`, `TauCeti.w1p0Submodule_subset_of_isClosed`

The proof also uses 312 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
