---
note: "Periodic-Max-Grad-Zero-Laplacian-Nonpos"
lean_digest: "sha256:a12a954c7ca4249e6829a7c3bafc607a91a318f236691b5dfb15589bfd49d694"
---

<!-- generated:start -->
# Proof of Periodic global maximum test for C2 functions

The record of the Lean proof of [[Periodic-Max-Grad-Zero-Laplacian-Nonpos]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.periodic_max_grad_zero_laplacian_nonpos`, in `MFG.Uniqueness.StationaryValue`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_nonpos`, `Int.floor_le`, `Int.lt_floor_add_one`, `add_zero`, `one_le_two`, `one_smul`, `zero_apply`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (21): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `IsLocalMax.deriv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `PiLp.continuous_toLp`, `PiLp.ext`, `contDiff_const`, `deriv_const'`, `hasDerivAt_id`, `isLocalMin_of_deriv_deriv_pos`
- Mathlib.Data (5): `Int.cast_neg`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`, `le_antisymm`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`
- Mathlib.Topology (10): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.smul`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 255 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
