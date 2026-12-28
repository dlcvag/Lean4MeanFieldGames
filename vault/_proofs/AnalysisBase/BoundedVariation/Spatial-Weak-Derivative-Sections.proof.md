---
note: "Spatial-Weak-Derivative-Sections"
lean_digest: "sha256:34c1033904a43c9b4701a0de6a19941ffa1edcb6d6c7271ab627f8a0988b951a"
---

<!-- generated:start -->
# Proof of Spatial weak derivatives restrict to almost every time section

The record of the Lean proof of [[Spatial-Weak-Derivative-Sections]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.spatial_weakDeriv_sections`, in `AnalysisBase.BoundedVariation.Sectional`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Cylinder-Weak-Derivatives]]
- [[Torus-Weak-Derivative]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Torus-Weak-Derivative-Haar-Converse]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `eq_neg_of_add_eq_zero_left`, `neg_add_cancel`, `one_mul`, `zero_add`
- Mathlib.Analysis (19): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearMap.flip_apply`, `DifferentiableAt.hasFDerivAt`, `HasCompactSupport.exists_bound_of_continuous`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `fderiv_const_mul`, `hasFDerivAt_prodMk_right`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.one_le`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_iUnion₂`
- Mathlib.MeasureTheory (30): `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.memLp_of_bilin`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.coeFn_toL1`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.prod_right_ae`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_ball_iff`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_prod`, `MeasureTheory.isSeparable_of_sigmaFinite`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `measurableSet_Ioo`, `measurable_subtype_coe`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.mem_iUnion`, `le_rfl`, `le_top`
- Mathlib.Topology (13): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `TopologicalSpace.isOpen_iUnion_countable`, `continuous_const`, `continuous_fst`, `continuous_snd`, `isClosed_eq`, `isCompact_univ_pi`, `isOpen_Ioo`

The proof also uses 339 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
