---
note: "Piola-Identity"
lean_digest: "sha256:076dd965f0f4faa1ae665407ca1e870d37b26a0837a69c9b52f595dc22db950d"
---

<!-- generated:start -->
# Proof of Piola identity

The record of the Lean proof of [[Piola-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.piola_identity`, in `AnalysisBase.Domains.TorusVectorCalculus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Equiv.sum_comp`, `Finset.mul_prod_erase`, `Finset.mul_sum`, `Finset.prod_congr`, `Finset.prod_insert`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_insert`, `Finset.sum_neg_distrib`, `Int.cast_mul`, `Pi.single_apply`, `add_apply`, `mul_left_comm`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_apply`, `sub_eq_zero_of_eq`, `sum_apply`, `zero_apply`
- Mathlib.Analysis (21): `ContDiff.clm_apply`, `ContDiff.contDiffAt`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `IsSymmSndFDerivAt.eq`, `contDiff_const`, `contDiff_piLp`, `contDiff_prod`, `fderiv_const_mul`, `fderiv_fun_const`, `fderiv_fun_mul`, `fderiv_fun_sum`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (12): `Finset.erase_eq_of_notMem`, `Finset.erase_insert`, `Finset.ext`, `Finset.induction_on`, `Finset.mem_erase`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_univ`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (2): `Equiv.Perm.sign_mul`, `Equiv.Perm.sign_swap`
- Mathlib.LinearAlgebra (5): `Matrix.adjugate_apply`, `Matrix.det_apply'`, `Matrix.det_transpose`, `Matrix.updateRow_apply`, `Matrix.updateRow_self`
- Mathlib.Logic (3): `Equiv.swap_apply_left`, `Equiv.swap_apply_of_ne_of_ne`, `Equiv.swap_apply_right`
- Mathlib.Order (1): `le_rfl`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
