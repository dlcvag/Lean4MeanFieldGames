---
note: "Lasry-Lions-Pairing-Iff-Matrix"
lean_digest: "sha256:43276880d10fcdb156fdfe6eda682cd8652e8ae4a0126d77f79933688753c32e"
---

<!-- generated:start -->
# Proof of Lasry-Lions pairing is nonnegative iff a symmetric matrix is positive semidefinite

The record of the Lean proof of [[Lasry-Lions-Pairing-Iff-Matrix]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg`, in `MFG.Uniqueness.LasryLionsMatrix`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Monotone-Operator]]

## Theorems used in the proof

- [[Monotone-Derivative-Criterion]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `add_zero`, `map_add`, `mul_one`, `neg_mul`, `one_ne_zero`, `one_smul`, `smul_eq_mul`, `smul_zero`, `zero_add`
- Mathlib.Analysis (15): `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffOn.contDiffAt`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.mul`, `HasDerivAt.mul_const`, `HasDerivAt.neg`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `hasDerivAt_id`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (1): `le_of_not_gt`
- Mathlib.Topology (3): `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.smul_apply`, `IsOpen.mem_nhds`

The proof also uses 246 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
