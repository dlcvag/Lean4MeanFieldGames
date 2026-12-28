---
note: "Flow-Invariant-Measure-Closed"
lean_digest: "sha256:24530254ef3b064dc3c86b9a2511b3ef0c92435be3e9ecf2c51f4f8da8977473"
---

<!-- generated:start -->
# Proof of Flow-invariant measures with integrable speed are closed

The record of the Lean proof of [[Flow-Invariant-Measure-Closed]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.isClosedMeasure_of_isFlowInvariant`, in `PDEBase.Control.MatherMeasures`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Phase-Space]]
- [[Closed-Measure]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Torus-Euler-Lagrange-Flow]]
- [[Flow-Invariant-Measure]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Euler-Lagrange-Flow-Continuous]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `AddSubgroup.mem_zmultiples_iff`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_add_cancel_right`, `neg_add_rev`, `neg_eq_zero`, `neg_smul`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (19): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.inner`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp_hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `PiLp.continuous_toLp`, `PiLp.ext`, `dist_zero_right`, `fderiv_comp_add_right`, `inner_gradient_left`, `norm_inner_le_norm`, `norm_nonneg`, `norm_zero`, `real_inner_comm`
- Mathlib.Basic (1): `ExistsUnique.unique`
- Mathlib.Data (5): `Int.cast_neg`, `Nat.cast_zero`, `Set.univ_inter`, `Subtype.prop`, `zsmul_eq_mul`
- Mathlib.GroupTheory (1): `QuotientAddGroup.eq`
- Mathlib.MeasureTheory (29): `Continuous.intervalIntegrable`, `Continuous.measurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.inner`, `Measurable.norm`, `Measurable.prodMk`, `MeasurableEquiv.measurable`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.MeasurePreserving.integrable_comp`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_const`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_map`, `MeasureTheory.integral_sub`, `MeasureTheory.measureReal_restrict_apply`, `Real.volume_real_Ioc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Order (5): `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `sup_of_le_left`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_pi`, `continuous_quotient_mk'`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 321 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
