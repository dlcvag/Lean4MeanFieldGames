---
note: "Lipschitz-Hamiltonian-Max-Min"
lean_digest: "sha256:852579c2de199b3b387d894c66a5112e2cd247ec71a43053ca34fbf85b352767"
---

<!-- generated:start -->
# Proof of A Lipschitz Hamiltonian as a sup-inf of affine functions on a ball

The record of the Lean proof of [[Lipschitz-Hamiltonian-Max-Min]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.lipschitz_hamiltonian_eq_max_min`, in `PDEBase.HamiltonJacobi.IsaacsHamiltonians`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_le`, `abs_neg`, `abs_of_pos`, `add_zero`, `div_one`, `inv_mul_cancel₀`, `inv_pos`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_mul`, `one_mul`, `one_ne_zero`, `sub_self`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (11): `abs_real_inner_le_norm`, `dist_zero_right`, `inner_smul_right`, `inner_zero_left`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (10): `LT.lt.ne'`, `ciInf_const`, `ciInf_le`, `ciSup_le`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_of_not_gt`, `le_rfl`, `ne_of_gt`
- Mathlib.Topology (2): `Metric.mem_closedBall`, `Metric.mem_closedBall_self`

The proof also uses 234 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
