---
note: "AG-Dense-Duality"
lean_digest: "sha256:39b062623cb15f847d182d981660ddbff6ea582d3976377bea34986e94e389d0"
---

<!-- generated:start -->
# Proof of Duality and optimality (Proposition 5.7)

The record of the Lean proof of [[AG-Dense-Duality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.dense_duality_optimality`, in `Papers.AshrafyanGomes2026.Headline`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Density]]
- [[AG-W110]]
- [[AG-Admissible-Variations]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-Class-A]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[AG-Dual-Field]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lp]]

## Theorems used in the proof

- [[Euclidean-L1-Norming-Field]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (50): `Even.pow_nonneg`, `Function.mem_support`, `Function.support_fun_zero`, `Function.support_mul_subset_right`, `Pi.add_apply`, `Pi.smul_apply`, `abs_add_le`, `abs_mul`, `abs_nonneg`, `abs_nonpos_iff`, `abs_of_nonneg`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_le_add`, `add_mul`, `add_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_one`, `even_two_mul`, `inv_mul_le_iff₀`, `le_abs_self`, `le_inv_mul_iff₀`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_left`, `mul_comm`, `mul_inv_cancel_left₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_sub`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_eq_mul`, `sq_abs`, `sq_le_one_iff_abs_le_one`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`
- Mathlib.Analysis (26): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.sub`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `HasCompactSupport.fderiv_apply`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.abs_le_sqrt`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.pi_ne_zero`, `Real.pi_pos`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `contDiff_const`, `contDiff_infty_iff_fderiv`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `support_fderiv_subset`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (5): `ENNReal.le_of_forall_pos_le_add`, `ENNReal.ofReal_add_le`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `NNReal.coe_pos`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_union`, `Set.union_subset`
- Mathlib.MeasureTheory (39): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `IsOpen.measurableSet`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.coeFn_toL1`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integrableOn_zero`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`
- Mathlib.Order (16): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `iInf₂_le`, `le_antisymm`, `le_iInf₂`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (20): `Continuous.mul`, `ContinuousLinearMap.smul_apply`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `HasCompactSupport.add`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.sub`, `HasCompactSupport.zero`, `IsClosed.closure_eq`, `IsClosed.union`, `closure_minimal`, `closure_mono`, `continuous_const`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 418 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
