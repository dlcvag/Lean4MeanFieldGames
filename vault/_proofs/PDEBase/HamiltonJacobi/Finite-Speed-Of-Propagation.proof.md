---
note: "Finite-Speed-Of-Propagation"
lean_digest: "sha256:c8682f5973caa04486ee3ca8bf995256a14d5280cdf2ddb0eea8c0d942d5290d"
---

<!-- generated:start -->
# Proof of Finite speed of propagation for Hamilton–Jacobi equations

The record of the Lean proof of [[Finite-Speed-Of-Propagation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.finite_speed_of_propagation`, in `PDEBase.HamiltonJacobi.FiniteSpeed`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Front-Propagation-Cone-Bound]]
- [[Viscosity-Subsolution-Difference]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `abs_sub`, `add_le_add`, `half_pos`, `sub_nonpos`
- Mathlib.Analysis (2): `Real.norm_eq_abs`, `dist_zero_right`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.prod_mono`
- Mathlib.Order (8): `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `le_trans`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (8): `Bornology.IsBounded.subset_closedBall`, `ContinuousOn.mono`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `isOpen_Ioo`

The proof also uses 189 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
