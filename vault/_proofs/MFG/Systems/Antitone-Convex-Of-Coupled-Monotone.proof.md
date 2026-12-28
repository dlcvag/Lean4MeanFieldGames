---
note: "Antitone-Convex-Of-Coupled-Monotone"
lean_digest: "sha256:32eec6f8298a1ecc615cbb2c8bac1e256579f2550c36a595849b1f1ac0a85616"
---

<!-- generated:start -->
# Proof of Density monotonicity and momentum convexity from coupled monotonicity

The record of the Lean proof of [[Antitone-Convex-Of-Coupled-Monotone]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Systems.antitone_convex_of_coupled_monotone`, in `MFG.Systems.HamiltonianBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Has-Gradient-At]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_sub_cancel`, `add_zero`, `mul_nonneg_iff_of_pos_left`, `mul_nonneg_iff_of_pos_right`, `mul_one`, `neg_eq_zero`, `one_smul`, `smul_sub`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (17): `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.add`, `HasDerivAt.congr_simp`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `HasGradientAt.hasFDerivAt`, `MonotoneOn.convexOn_of_deriv`, `convex_univ`, `hasDerivAt_const`, `hasDerivAt_id`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_zero_right`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (6): `LE.le.eq_or_lt`, `LT.lt.le`, `Monotone.monotoneOn`, `Set.mem_Ici`, `le_of_eq`, `le_of_not_gt`
- Mathlib.Topology (5): `ContinuousAt.continuousWithinAt`, `ContinuousOn.add`, `ContinuousOn.const_mul`, `closure_Ioi`, `le_on_closure`

The proof also uses 263 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
