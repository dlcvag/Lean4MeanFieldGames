---
note: "Potential-Finite-State-Total-Hamiltonian-Deriv-Zero"
lean_digest: "sha256:750aca0e937f5efa57b64ef11502dc29ec6a861f2e87bca6d22d93f84d80bae4"
---

<!-- generated:start -->
# Proof of Vanishing time derivative of the total Hamiltonian in potential finite-state MFGs

The record of the Lean proof of [[Potential-Finite-State-Total-Hamiltonian-Deriv-Zero]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero`, in `MFG.Potential.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Difference-Vector]]
- [[Continuous-Time-Finite-State-MFG-Solution]]

### Used only in the proof

- [[Notation]]
- [[Finite-State-Kolmogorov-Solution]]

## Theorems used in the proof

- [[Kolmogorov-Mass-Conservation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `mul_assoc`, `mul_neg`, `mul_sub`, `neg_apply`, `smul_apply`, `sub_eq_add_neg`, `sub_self`, `sub_zero`, `sum_apply`
- Mathlib.Analysis (6): `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.fun_mul`, `HasDerivWithinAt.fun_sub`, `HasDerivWithinAt.fun_sum`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `hasDerivWithinAt_pi`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (1): `LE.le.trans`

The proof also uses 164 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
