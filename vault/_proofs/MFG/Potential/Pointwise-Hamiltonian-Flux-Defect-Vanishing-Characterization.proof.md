---
note: "Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization"
lean_digest: "sha256:fd70cf8158e4a05c6bf14eff92e8f2ad15707d786c94894ffc44a2e5f5042153"
---

<!-- generated:start -->
# Proof of Pointwise Hamiltonian-flux defect vanishing characterization

The record of the Lean proof of [[Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.hamiltonian_flux_defect_eq_zero_iff`, in `MFG.Potential.Defect`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Hamiltonian-Lagrangian]]
- [[Mathlib-Convex-On]]
- [[Potential-Perspective-Functional]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `add_assoc`, `add_left_comm`, `add_smul`, `add_sub_cancel`, `add_zero`, `div_one`, `inv_mul_cancel₀`, `mul_eq_zero`, `mul_inv_cancel₀`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_smul`, `neg_zero`, `one_smul`, `smul_add`, `smul_neg`, `smul_smul`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_apply`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (15): `ContinuousLinearMap.hasFDerivAt`, `ConvexOn.le_slope_of_hasDerivWithinAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.sub`, `IsLocalMax.hasFDerivAt_eq_zero`, `convex_univ`, `hasDerivAt_id`, `inner_self_eq_zero`, `inner_sub_left`, `inner_sub_right`, `real_inner_smul_left`
- Mathlib.Data (8): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_mul`, `EReal.coe_mul_top_of_pos`, `EReal.coe_ne_bot`, `EReal.toReal_coe`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (9): `Filter.univ_mem`, `LE.le.eq_or_lt`, `LT.lt.ne'`, `iSup_le`, `le_antisymm`, `le_bot_iff`, `le_iSup_of_le`, `le_of_not_gt`, `lt_irrefl`
- Mathlib.Topology (2): `ContinuousLinearMap.ext_iff`, `IsMaxOn.isLocalMax`

The proof also uses 234 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
