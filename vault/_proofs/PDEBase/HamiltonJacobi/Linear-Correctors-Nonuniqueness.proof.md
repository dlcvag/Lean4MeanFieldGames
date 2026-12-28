---
note: "Linear-Correctors-Nonuniqueness"
lean_digest: "sha256:01644a08b03fab62638f84d78f09f5de14dd2ab4d7f72a0778da3e62e899fa21"
---

<!-- generated:start -->
# Proof of Linear functions solve H(Dv) = H(q), and only the zero one is bounded

The record of the Lean proof of [[Linear-Correctors-Nonuniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `abs_of_pos`, `div_one`, `le_abs_self`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_self`
- Mathlib.Analysis (11): `ContDiff.contDiffOn`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `HasFDerivAt.fderiv`, `LinearIsometryEquiv.symm_apply_apply`, `Real.norm_eq_abs`, `inner_smul_right`, `inner_zero_left`, `mem_closedBall_zero_iff`, `norm_pos_iff`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `ne_of_gt`
- Mathlib.Topology (4): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_singleton`, `isOpen_univ`

The proof also uses 252 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
