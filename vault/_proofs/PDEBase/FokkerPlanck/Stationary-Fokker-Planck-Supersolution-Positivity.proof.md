---
note: "Stationary-Fokker-Planck-Supersolution-Positivity"
lean_digest: "sha256:0ba50c2ec23cf2354846590c2a0e7637284cea8c22f6a02ff4af8f5f777c912a"
---

<!-- generated:start -->
# Proof of Positivity dichotomy for stationary Fokker–Planck supersolutions

The record of the Lean proof of [[Stationary-Fokker-Planck-Supersolution-Positivity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.stationary_fokker_planck_supersolution_pos_or_zero`, in `PDEBase.FokkerPlanck.StationaryPositivity`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_mul`, `Pi.single_apply`, `add_apply`, `div_one`, `inv_pos`, `lt_add_one`, `map_neg`, `map_sum`, `mul_ite`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `one_mul`, `one_ne_zero`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (22): `ContDiff.contDiffAt`, `ContDiffAt.comp`, `ContDiffAt.continuousAt`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContinuousAt.clm_apply`, `ContinuousAt.norm`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.differentiableAt`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `PiLp.ext`, `WithLp.ofLp_sum`, `fderiv_fun_mul`, `iteratedFDeriv_two_apply`
- Mathlib.Data (3): `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (9): `Filter.Eventually.mono`, `Filter.Tendsto.eventually`, `LT.lt.le`, `LT.lt.ne'`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`
- Mathlib.Topology (9): `ContinuousAt.const_mul`, `ContinuousAt.const_smul`, `ContinuousAt.neg`, `ContinuousOn.continuousAt`, `Filter.Tendsto.max`, `Iio_mem_nhds`, `IsOpen.mem_nhds`, `continuousAt_const`, `tendsto_finsetSum`
- TauCeti.Analysis (1): `TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn`

The proof also uses 376 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
