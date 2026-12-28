---
note: "Cylinder-Sobolev-Max"
lean_digest: "sha256:189c046a43fd7f4c0c8e0c381e1979263d5dc45d15c2e237f83e8cfc010eb2f4"
---

<!-- generated:start -->
# Proof of Pointwise maximum in the cylinder Sobolev space

The record of the Lean proof of [[Cylinder-Sobolev-Max]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_sobolev_max`, in `AnalysisBase.Sobolev.CylinderLattice`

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
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Cylinder-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Cylinder-Weak-Derivatives]]

## Theorems used in the proof

- [[Cylinder-Space-Positive-Part]]
- [[Cylinder-Time-Positive-Part]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `LinearMap.mem_ker`, `Pi.add_apply`, `Pi.sub_apply`, `Submodule.mem_iInf`, `abs_nonneg`, `add_apply`, `add_sub_cancel`, `add_zero`, `eq_neg_iff_add_eq_zero`, `eq_neg_of_add_eq_zero_left`, `le_abs_self`, `mul_le_mul_of_nonneg_right`, `one_mul`, `sub_nonneg`, `sub_nonpos`, `sub_pos`
- Mathlib.Analysis (2): `norm_mul`, `norm_zero`
- Mathlib.Basic (1): `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (24): `ContinuousLinearMap.lpPairing_eq_integral`, `Measurable.aestronglyMeasurable`, `Measurable.ite`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.measurable_mk`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.sup`, `MeasureTheory.MemLp.zero`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_congr_ae`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (13): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_of_not_ge`, `le_top`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `not_lt`

The proof also uses 234 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
