---
note: "Torus-Second-Order-Quadratic-Gibbs-Exists"
lean_digest: "sha256:939a9732dee23e1324cd3f8fbd2e3ec6b61885042eba38fc9f24552e32623552"
---

<!-- generated:start -->
# Proof of Existence of a second-order torus quadratic-Gibbs MFG solution

The record of the Lean proof of [[Torus-Second-Order-Quadratic-Gibbs-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.torus_second_order_quadratic_gibbs_exists`, in `MFG.LinearQuadratic.TorusQuadratic`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Gibbs-Boltzmann-Stationary-Fokker-Planck]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Finset.sum_congr`, `add_apply`, `add_sub_cancel`, `add_zero`, `inv_mul_cancel₀`, `inv_ne_zero`, `inv_pos`, `mul_assoc`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_mul`, `one_smul`, `smul_apply`, `smul_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`
- Mathlib.Analysis (43): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.inner`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiff.sum`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `EuclideanSpace.basisFun_apply`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasGradientAt.gradient`, `InnerProductSpace.toDual_apply_apply`, `LinearIsometryEquiv.contDiff`, `LinearMap.trace_eq_sum_inner`, `PiLp.ext`, `Real.contDiff_exp`, `Real.exp_add`, `Real.exp_pos`, `Real.log_exp`, `Real.log_inv`, `Real.log_mul`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `differentiableAt_const`, `fderiv_comp_add_right`, `gradient_fun_const'`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_left`, `inner_smul_left`, `real_inner_comm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (20): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.setIntegral_nonneg`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (5): `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `lt_of_le_of_ne`
- Mathlib.Topology (15): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `IsOpen.preimage`, `continuousOn_const`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_set_pi`

The proof also uses 453 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
