---
note: "Lagrangian-Inherited-Properties"
lean_digest: "sha256:586d9fb0f06ebce38ac96faf5f112e2903c84650afa18329d670a0ff665a42a7"
---

<!-- generated:start -->
# Proof of Properties of the Lagrangian inherited from the Hamiltonian

The record of the Lean proof of [[Lagrangian-Inherited-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_bounded_on_ball`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_uniformContinuousOn_ball`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_uniform_superlinear`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_tendsto_iInf_div_norm`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_subdifferential_zero_bounded`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_subgradient_zero_bounded`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]
- [[Superlinear-Growth]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_pos`, `add_pos'`, `conj_trivial`, `div_mul_cancel₀`, `div_one`, `div_pos`, `half_pos`, `inv_mul_cancel₀`, `le_abs_self`, `le_div_iff₀`, `map_neg`, `map_zero`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_le_abs`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_eq_mul`, `smul_smul`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (22): `ContinuousLinearMap.opNorm_le_bound`, `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_zero_right`, `innerSL_apply_norm`, `inner_smul_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (8): `EReal.coe_le_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (29): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `iSup_le`, `le_antisymm`, `le_ciInf`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `sup_of_le_left`
- Mathlib.Topology (11): `Continuous.continuousOn`, `Continuous.sub`, `ContinuousOn.mono`, `IsCompact.exists_isMaxOn`, `Metric.mem_ball`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousOn_univ`, `dist_comm`, `dist_self`, `isOpen_univ`

The proof also uses 378 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
