---
note: "Stationary-Torus-Potential-MFG-Saddle-Point-Optimality"
lean_digest: "sha256:4f9699783a923593b6b0deb5f986ab20d48bfa65bdfe3a0d5e17386390f21c2f"
---

<!-- generated:start -->
# Proof of Stationary torus potential-MFG saddle-point optimality

The record of the Lean proof of [[Stationary-Torus-Potential-MFG-Saddle-Point-Optimality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.torus_stationary_potential_mfg_saddle_point`, in `MFG.Potential.ClassicalOptimality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
- [[Hamiltonian-Lagrangian]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Potential-Perspective-Functional]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Smooth-Torus-Test-Gradient-And-Laplacian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]]
- [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization]]
- [[Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `mul_assoc`, `mul_one`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (6): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearMap.contDiff`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (18): `Continuous.measurable`, `ContinuousLinearMap.memLp_of_bilin`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `measurable_subtype_coe`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LT.lt.le`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (7): `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `continuous_finsetSum`, `isCompact_univ_pi`

The proof also uses 282 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
