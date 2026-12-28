---
note: "Mechanical-Hamiltonian-Legendre"
lean_digest: "sha256:aae3fde8bc11c10343491a3cd2fee10f518084a30944dfbdbda2c73820100813"
---

<!-- generated:start -->
# Proof of The mechanical Hamiltonian and its Legendre transform

The record of the Lean proof of [[Mechanical-Hamiltonian-Legendre]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.mechanicalHamiltonian_eq_iSup`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_mechanical`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`
- `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_mechanical_biconjugate`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Even.pow_nonneg`, `div_pos`, `even_two_mul`, `mul_nonneg`, `neg_eq_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`
- Mathlib.Analysis (3): `norm_sub_sq_real`, `real_inner_comm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (4): `EReal.coe_le_coe_iff`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (7): `ciSup_le`, `iSup_le`, `le_antisymm`, `le_ciSup`, `le_iSup`, `le_of_lt`, `le_of_not_gt`

The proof also uses 237 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
