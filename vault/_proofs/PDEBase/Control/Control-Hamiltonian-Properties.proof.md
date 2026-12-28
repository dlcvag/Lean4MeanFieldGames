---
note: "Control-Hamiltonian-Properties"
lean_digest: "sha256:d4bddd18ea34fee04d2b391fcc99fbdf4782fc5752df38a90f9c2e116a5cef32"
---

<!-- generated:start -->
# Proof of Continuity, convexity and Lipschitz bounds for the control Hamiltonian

The record of the Lean proof of [[Control-Hamiltonian-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.convexOn_controlHamiltonian`, in `PDEBase.Control.ControlHamiltonian`
- `PDEBase.Control.continuous_controlHamiltonian`, in `PDEBase.Control.ControlHamiltonian`
- `PDEBase.Control.abs_controlHamiltonian_sub_momentum_le`, in `PDEBase.Control.ControlHamiltonian`
- `PDEBase.Control.abs_controlHamiltonian_sub_space_le`, in `PDEBase.Control.ControlHamiltonian`
- `PDEBase.Control.abs_controlHamiltonian_sub_le`, in `PDEBase.Control.ControlHamiltonian`

## Prerequisites

### Used in the statement

- [[Control-Hamiltonian]]
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_sub_comm`, `add_le_add`, `add_mul`, `add_nonneg`, `add_zero`, `div_pos`, `le_abs_self`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_pos`, `neg_eq_zero`, `neg_le_abs`, `one_mul`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (9): `abs_real_inner_le_norm`, `convex_univ`, `dist_eq_norm`, `inner_add_right`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_nonneg`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (10): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `ciSup_le`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`
- Mathlib.Topology (3): `Metric.continuous_iff`, `Real.dist_eq`, `dist_comm`

The proof also uses 191 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
