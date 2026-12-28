---
note: "Power-Hamiltonian-Convexity-Growth"
lean_digest: "sha256:b817280b5dfd83726060b85682a57decc5cb8edbbd187917430a18658003c521"
---

<!-- generated:start -->
# Proof of Convexity, superlinearity and coercivity of the power Hamiltonian

The record of the Lean proof of [[Power-Hamiltonian-Convexity-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.powerHamiltonian_convexOn_iff`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`
- `PDEBase.HamiltonJacobi.powerHamiltonian_uniform_superlinear`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`
- `PDEBase.HamiltonJacobi.powerHamiltonian_tendsto_iInf_div_norm`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`
- `PDEBase.HamiltonJacobi.powerHamiltonian_one_coercive`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`
- `PDEBase.HamiltonJacobi.powerHamiltonian_one_not_superlinear`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_nonneg`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `inv_mul_cancel₀`, `le_div_iff₀`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg_of_pos`, `one_div`, `one_div_mul_cancel`, `one_smul`, `pow_one`, `smul_smul`, `smul_zero`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (17): `ConvexOn.add_const`, `PiLp.norm_single`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_lt_rpow_of_exponent_lt`, `Real.rpow_mul`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `convexOn_rpow`, `convex_univ`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (19): `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `ciInf_le`, `le_ciInf`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`

The proof also uses 297 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
