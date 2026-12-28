---
note: "Isaacs-Example-Abs-Difference"
lean_digest: "sha256:bbb9a43dee3397fe28333e0a97b2086a328f8bc92ff16e27036ca8868cacbf5a"
---

<!-- generated:start -->
# Proof of The Hamiltonian |p1| - |p2| as the Hamiltonian of a game with a value

The record of the Lean proof of [[Isaacs-Example-Abs-Difference]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example3_7_lowerIsaacsHamiltonian`, in `PDEBase.HamiltonJacobi.TerminalViscosity`
- `PDEBase.HamiltonJacobi.example3_7_upperIsaacsHamiltonian`, in `PDEBase.HamiltonJacobi.TerminalViscosity`
- `PDEBase.HamiltonJacobi.example3_7_minimaxCondition`, in `PDEBase.HamiltonJacobi.TerminalViscosity`

## Prerequisites

### Used in the statement

- [[Isaacs-Hamiltonians]]
- [[Isaacs-Minimax-Condition]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Fin.sum_univ_two`, `Real.ringHom_apply`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `add_zero`, `le_abs_self`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `neg_mul`, `one_mul`
- Mathlib.Analysis (1): `PiLp.inner_apply`
- Mathlib.Data (3): `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (10): `LE.le.trans`, `ciInf_le`, `ciSup_le`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_of_not_gt`, `le_refl`, `le_trans`, `not_le`

The proof also uses 162 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
