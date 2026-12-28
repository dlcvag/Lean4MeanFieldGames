---
note: "Hopf-Lax-Quadratic-Hamiltonian"
lean_digest: "sha256:cc0ed561b748c9ac3157dbf8556dc5aa9232ba923603bec81a30e1b03df07bfa"
---

<!-- generated:start -->
# Proof of The Hopf–Lax formula for the quadratic Hamiltonian

The record of the Lean proof of [[Hopf-Lax-Quadratic-Hamiltonian]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_quadratic_isLeast`, in `PDEBase.HamiltonJacobi.HopfLaxEnvelope`
- `PDEBase.HamiltonJacobi.hopfLax_quadratic_eq_iInf`, in `PDEBase.HamiltonJacobi.HopfLaxEnvelope`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Lagrangian-Of-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Mechanical-Hamiltonian-Legendre]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_zero`, `div_one`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (10): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.subset_univ`
- Mathlib.Order (21): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `IsLeast.csInf_eq`, `LE.le.trans`, `LT.lt.le`, `ciInf_le`, `le_antisymm`, `le_ciInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `ne_of_gt`, `not_le`
- Mathlib.Topology (16): `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.comp`, `Continuous.const_smul`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `ContinuousOn.mono`, `IsCompact.exists_isMinOn`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `dist_comm`, `isOpen_univ`

The proof also uses 343 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
