---
note: "Vanishing-Viscosity-Cauchy-Existence"
lean_digest: "sha256:5f5c100a867e566b7a803b7462c71f8d29dc7101b24ad72bd99efddddab8a356"
---

<!-- generated:start -->
# Proof of Existence of a viscosity solution of the Cauchy problem by vanishing viscosity, with nothing assumed on the viscous solutions

The record of the Lean proof of [[Vanishing-Viscosity-Cauchy-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.vanishing_viscosity_cauchy`, in `PDEBase.HamiltonJacobi.VanishingViscosityCauchy`
- `PDEBase.HamiltonJacobi.tran_theorem_1_13_unconditional`, in `PDEBase.HamiltonJacobi.VanishingViscosityCauchy`

## Prerequisites

### Used in the statement

- [[Bounded-Hamiltonian]]
- [[Heat-Regular-Function]]
- [[Mathlib-Strong-Dual]]
- [[Riesz-Covector-To-Vector]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]
- [[Viscous-HJ-Bounded-Classical-Solution]]
- [[Viscous-HJ-Closed-Solution]]
- [[Viscous-HJ-Global-Solution]]
- [[Viscous-HJ-Initial-Datum]]

### Used only in the proof

- [[Notation]]
- [[Bernstein-Coercivity]]

## Theorems used in the proof

- [[Vanishing-Viscosity-Limit]]
- [[Viscous-HJ-Bernstein-Gradient-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `Finset.prod_const`, `Finset.sum_congr`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_zero`, `div_pos`, `inv_mul_lt_iff₀`, `le_abs_self`, `lt_add_one`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `pow_le_one₀`, `pow_le_pow_left₀`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `zero_le_one`
- Mathlib.Analysis (23): `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_iteratedFDeriv`, `ContDiff.differentiable`, `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContinuousLinearMap.iteratedFDeriv_comp_right`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousMultilinearMap.norm_compContinuousLinearMap_le`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `IsCompact.exists_bound_of_continuousOn`, `contDiff_snd`, `hasFDerivAt_snd`, `iteratedFDeriv_two_apply`, `mem_closedBall_zero_iff`, `norm_map`, `norm_nonneg`, `norm_snd_le`
- Mathlib.Data (7): `Finset.card_univ`, `Fintype.card_fin`, `Matrix.cons_val_fin_one`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.Order (14): `Filter.Tendsto.comp`, `Filter.Tendsto.const_mul_atTop`, `Filter.tendsto_atTop_add_const_right`, `LE.le.trans`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_of_le_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousOn.comp`, `ContinuousWithinAt.mono_of_mem_nhdsWithin`, `Filter.Tendsto.div_atTop`, `Ioc_mem_nhds`, `IsOpen.prod`, `continuous_swap`, `isOpen_Iio`, `isOpen_univ`, `mem_nhdsWithin`, `tendsto_const_nhds`

The proof also uses 440 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
