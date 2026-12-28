---
note: "Torus-Sobolev-Smooth-Multiplier"
lean_digest: "sha256:4b4edbb6b072168ce3297b201de547c6bf16f949e09c476c9c341252eb6a5ade"
---

<!-- generated:start -->
# Proof of Smooth multipliers in the torus Sobolev space

The record of the Lean proof of [[Torus-Sobolev-Smooth-Multiplier]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier`, in `AnalysisBase.Sobolev.TorusProducts`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Weak-Derivative-Haar-Converse]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `abs_nonneg`, `add_apply`, `add_mul`, `le_abs_self`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_eq_zero`, `one_smul`, `smul_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (12): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.clm_apply`, `Continuous.norm`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `norm_mul`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (3): `Nat.cast_zero`, `Set.mem_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (31): `AddCircle.measurePreserving_mk`, `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_le_lpNorm_exponent_top`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `measurable_subtype_coe`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`
- Mathlib.Topology (8): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `isCompact_univ_pi`

The proof also uses 322 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
