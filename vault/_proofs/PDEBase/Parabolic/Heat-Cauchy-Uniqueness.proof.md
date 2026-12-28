---
note: "Heat-Cauchy-Uniqueness"
lean_digest: "sha256:08ad002dd299faa7e4b513a2eea7947ec1caa8fb19fa2e9bbf7c32ca2ae1cbf6"
---

<!-- generated:start -->
# Proof of Uniqueness for the Cauchy problem of the heat equation

The record of the Lean proof of [[Heat-Cauchy-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.heat_cauchy_uniqueness`, in `PDEBase.Parabolic.HeatCauchyMaximum`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Heat-Cauchy-Maximum-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Finset.sum_congr`, `Finset.sum_sub_distrib`, `add_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `neg_eq_zero`, `neg_le_abs`, `one_ne_zero`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_self`
- Mathlib.Analysis (15): `ContDiff.contDiffAt`, `ContDiff.differentiable`, `ContDiff.sub`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffOn.contDiffAt`, `ContDiffOn.differentiableOn`, `ContDiffOn.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `Real.exp_le_exp`, `derivWithin_fun_sub`, `deriv_sub`, `fderiv_fun_sub`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (9): `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Ioc_self`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_max_of_lt_left`
- Mathlib.Topology (4): `ContinuousLinearMap.ext`, `ContinuousOn.congr`, `ContinuousOn.sub`, `Ioc_mem_nhds`

The proof also uses 249 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
