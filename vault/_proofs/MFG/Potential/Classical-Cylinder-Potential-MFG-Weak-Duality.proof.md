---
note: "Classical-Cylinder-Potential-MFG-Weak-Duality"
lean_digest: "sha256:83db1c0b7f5f8ad8d6de934ce3c69d1fc159a179d81e249a80cdf96b4daed727"
---

<!-- generated:start -->
# Proof of Classical cylinder potential-MFG weak duality

The record of the Lean proof of [[Classical-Cylinder-Potential-MFG-Weak-Duality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.cylinder_primal_dual_weak_duality_c1`, in `MFG.Potential.ClassicalOptimality`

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
- [[Cylinder-Test-Spatial-Gradient]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
- [[Hamiltonian-Lagrangian]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Potential-Perspective-Functional]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]]
- [[Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_nonneg_of_nonpos_of_nonpos`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (2): `ContDiff.continuous`, `Continuous.norm`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (14): `Continuous.measurable`, `ContinuousLinearMap.memLp_of_bilin`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasureTheory.Integrable.add`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.integral_add`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `measurable_subtype_coe`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (9): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 256 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
