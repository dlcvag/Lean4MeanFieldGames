---
note: "Potential-Simplex-Minimizer-And-VI"
lean_digest: "sha256:481da307d38b8511dd95b74122a62abfbc412f5b2c61714565ccdc17a9dd2817"
---

<!-- generated:start -->
# Proof of Potential minimizer and simplex variational inequality

The record of the Lean proof of [[Potential-Simplex-Minimizer-And-VI]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.exists_potential_minimizer_and_vi`, in `MFG.Potential.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Probability-Simplex]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[ProbSimplex-Compact-And-Convex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Finset.sum_pi_single'`, `Pi.single_congr`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_zero`, `div_nonneg`, `sub_add_cancel`, `sub_nonneg`, `sub_pos`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (2): `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `hasDerivWithinAt_iff_tendsto_slope`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (8): `Eq.trans_le`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.notMem_Ioi`, `Set.sdiff_singleton_eq_self`, `le_rfl`
- Mathlib.Topology (3): `Ioo_mem_nhdsGT`, `IsCompact.exists_isMinOn`, `ge_of_tendsto`

The proof also uses 195 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
