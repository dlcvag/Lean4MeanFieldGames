---
note: "Legendre-Transform-Duality"
lean_digest: "sha256:0c3915f2b9a6c6a49d22f56662844321571475763baaf790d9cd6d927ecbcffa"
---

<!-- generated:start -->
# Proof of Convex duality for the Legendre transform of a convex superlinear Hamiltonian

The record of the Lean proof of [[Legendre-Transform-Duality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_eq_iSup`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.convexOn_lagrangianOfHamiltonian`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.superlinear_lagrangianOfHamiltonian`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_biconjugate`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Biconjugate]]
- [[Conjugate-Convex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `abs_of_pos`, `div_le_one`, `div_mul_cancel₀`, `div_one`, `div_pos`, `le_abs_self`, `le_div_iff₀`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_le_abs`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_eq_zero_of_eq`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (13): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.apply_symm_apply`, `Real.norm_eq_abs`, `convex_univ`, `dist_zero_right`, `inner_smul_right`, `inner_zero_right`, `norm_nonneg`, `norm_smul`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (10): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (25): `Equiv.iSup_comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `ciSup_le`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_ciSup`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_not_gt`, `le_refl`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `ne_of_gt`
- Mathlib.Topology (11): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.lowerSemicontinuous`, `Continuous.sub`, `ContinuousOn.mono`, `IsCompact.exists_isMaxOn`, `Metric.mem_closedBall`, `continuousOn_univ`, `continuous_coe_real_ereal`, `dist_self`, `isOpen_univ`

The proof also uses 348 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
