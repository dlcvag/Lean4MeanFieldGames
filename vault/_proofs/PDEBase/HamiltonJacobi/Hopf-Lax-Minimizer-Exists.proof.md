---
note: "Hopf-Lax-Minimizer-Exists"
lean_digest: "sha256:575bf56550c4dd9fa7f75879c1fa1379cf34e7c7776b308baf1f4ebc3910ba7b"
---

<!-- generated:start -->
# Proof of Attainment of the minimum in the Hopf–Lax formula

The record of the Lean proof of [[Hopf-Lax-Minimizer-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_isLeast`, in `PDEBase.HamiltonJacobi.HopfLaxValue`

## Prerequisites

### Used in the statement

- [[Hopf-Lax-Function]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `abs_nonneg`, `div_one`, `inv_nonneg`, `le_abs_self`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_le_abs`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (8): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `dist_eq_norm`, `dist_zero_right`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.subset_univ`
- Mathlib.Order (15): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `IsLeast.csInf_eq`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `ne_of_gt`, `not_le`, `sInf_range`
- Mathlib.Topology (18): `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.fun_const_smul`, `Continuous.fun_sub`, `Continuous.prodMk`, `ContinuousOn.mono`, `IsCompact.exists_isMinOn`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `continuousOn_univ`, `continuous_add`, `continuous_const`, `continuous_id'`, `dist_comm`, `isOpen_univ`

The proof also uses 271 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
