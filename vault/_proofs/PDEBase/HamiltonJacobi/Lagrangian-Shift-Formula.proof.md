---
note: "Lagrangian-Shift-Formula"
lean_digest: "sha256:81036dc319c63d9d3fa18575e9934ae9eb75c08cdca957756655c3bebae474a6"
---

<!-- generated:start -->
# Proof of The Legendre transform of a shifted Hamiltonian

The record of the Lean proof of [[Lagrangian-Shift-Formula]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_shift`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Legendre-Transform-Duality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `abs_nonneg`, `add_smul`, `add_sub_cancel`, `le_abs_self`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_pos`, `one_smul`, `smul_add`, `zero_add`
- Mathlib.Analysis (11): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `convex_univ`, `dist_zero_right`, `inner_add_left`, `inner_sub_left`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `real_inner_le_norm`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.Order (20): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciSup_le`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `lt_of_not_ge`
- Mathlib.Topology (2): `ContinuousOn.mono`, `isOpen_univ`

The proof also uses 254 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
