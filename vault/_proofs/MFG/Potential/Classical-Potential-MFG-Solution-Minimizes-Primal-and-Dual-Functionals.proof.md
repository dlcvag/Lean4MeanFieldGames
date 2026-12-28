---
note: "Classical-Potential-MFG-Solution-Minimizes-Primal-and-Dual-Functionals"
lean_digest: "sha256:6d59e62578cc07a9e70c659b7572e471aca9a7dc56a053b8aea85674b70c458f"
---

<!-- generated:start -->
# Proof of Classical potential-MFG solution minimizes primal and dual functionals

The record of the Lean proof of [[Classical-Potential-MFG-Solution-Minimizes-Primal-and-Dual-Functionals]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.cylinder_classical_solution_minimizes_primal_and_dual`, in `MFG.Potential.ClassicalOptimality`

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
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Potential-Perspective-Functional]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]]
- [[Classical-Cylinder-Potential-MFG-Weak-Duality]]
- [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_comm`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (8): `ContinuousLinearMap.memLp_of_bilin`, `MeasureTheory.Integrable.add`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (6): `Filter.Eventually.mono`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `le_of_not_gt`, `le_rfl`

The proof also uses 203 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
