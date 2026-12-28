---
note: "Effective-Hamiltonian-Flat-Part"
lean_digest: "sha256:6fe4ce6d4e4c8c50e7aca8e025b4302987b0608a2794c97ddeac5479d84c4a71"
---

<!-- generated:start -->
# Proof of Flat part of the effective Hamiltonian of a mechanical Hamiltonian with trapped wells

The record of the Lean proof of [[Effective-Hamiltonian-Flat-Part]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hasFlatPartAtMin_iff_of_isMinOn`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_eq_zero_near_zero`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`
- `PDEBase.HamiltonJacobi.hasFlatPartAtMin_effectiveHamiltonian_half_sq_sub`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianFlatParts`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Flat-Part-At-Minimum]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Effective-Hamiltonian-Inf-Sup]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Effective-Hamiltonian-Mechanical-Minimum]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Finset.sum_eq_single`, `Function.mem_support`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Nat.le_ceil`, `abs_le`, `abs_lt`, `abs_of_nonneg`, `add_neg_cancel`, `add_zero`, `div_one`, `div_pos`, `finsum_comp_equiv`, `finsum_congr`, `finsum_eq_sum_of_support_subset`, `map_add`, `map_neg`, `map_zero`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_nonpos`, `zero_add`
- Mathlib.Analysis (52): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.norm`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.differentiableAt`, `ContinuousLinearMap.fderiv`, `Differentiable.add_const`, `Differentiable.comp`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sum`, `InnerProductSpace.toDual_apply_apply`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_apply`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `continuous_norm`, `differentiable_id`, `dist_zero_right`, `fderiv_comp`, `fderiv_comp_add_right`, `fderiv_const_apply`, `fderiv_fun_mul`, `fderiv_fun_neg`, `fderiv_of_notMem_tsupport`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_zero`
- Mathlib.Data (16): `Finset.mem_coe`, `Fintype.mem_piFinset`, `Int.cast_add`, `Int.cast_natCast`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.ext`, `Set.mem_ofPred_eq`, `Set.mem_univ`, `Set.prod_mono`, `eq_natCast`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (2): `Equiv.injective`, `Function.ne_iff`
- Mathlib.Order (16): `Filter.mp_mem`, `Filter.univ_mem'`, `Finset.mem_Icc`, `LE.le.trans`, `LT.lt.le`, `isMinOn_univ_iff`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `ne_of_gt`
- Mathlib.Topology (34): `Bornology.IsBounded.subset_closedBall`, `Continuous.comp`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsClosed.prod`, `IsCompact.diff`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.inter_right`, `IsCompact.isBounded`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `Metric.closure_thickening_subset_cthickening`, `Metric.cthickening_subset_thickening'`, `Metric.isOpen_ball`, `Metric.isOpen_thickening`, `Metric.mem_ball_self`, `Metric.self_subset_thickening`, `Metric.thickening_subset_cthickening`, `closure_minimal`, `continuous_const`, `continuous_snd`, `interior_maximal`, `isClosed_closure`, `isClosed_eq`, `isClosed_univ`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_univ`, `subset_closure`, `subset_tsupport`

The proof also uses 531 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
