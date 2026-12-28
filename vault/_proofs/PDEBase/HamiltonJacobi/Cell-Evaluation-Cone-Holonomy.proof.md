---
note: "Cell-Evaluation-Cone-Holonomy"
lean_digest: "sha256:c6c12ccc85abf1d89d5635303ab861ba8945cc8e72c1ecbbfc66b2eb2a0eec0d"
---

<!-- generated:start -->
# Proof of Functionals nonnegative on the cell evaluation cone annihilate gradients

The record of the Lean proof of [[Cell-Evaluation-Cone-Holonomy]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.grad_inner_mem_evalConeZero`, in `PDEBase.HamiltonJacobi.EvaluationCones`
- `PDEBase.HamiltonJacobi.linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero`, in `PDEBase.HamiltonJacobi.EvaluationCones`
- `PDEBase.HamiltonJacobi.isPeriodicContinuousOnBall_grad_inner`, in `PDEBase.HamiltonJacobi.EvaluationCones`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Cost-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
- [[Evaluation-Cones]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subdifferential-Within]]
- [[Mathlib-Strong-Dual]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Submodule.neg_mem`, `map_neg`, `one_ne_zero`, `sub_neg_eq_add`, `sub_self`, `zero_add`
- Mathlib.Analysis (17): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.of_le`, `Continuous.inner`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `LinearIsometryEquiv.continuous`, `hasFDerivAt_id`, `inner_neg_left`, `real_inner_comm`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (4): `LT.lt.le`, `csSup_le`, `le_of_not_gt`, `le_refl`
- Mathlib.Topology (8): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.neg`, `ContinuousLinearMap.comp_id`, `Metric.mem_closedBall_self`, `continuous_fst`, `continuous_snd`, `isOpen_univ`

The proof also uses 237 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
