---
note: "Hopf-Lax-Semiconcavity-Initial-Data"
lean_digest: "sha256:6bf524a3cc2bf9879b2b28d079c39e1f99a400ff9486cdee1b27d7b6efd25023"
---

<!-- generated:start -->
# Proof of Semiconcavity of the Hopf–Lax formula from semiconcave initial data

The record of the Lean proof of [[Hopf-Lax-Semiconcavity-Initial-Data]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_initial`, in `PDEBase.HamiltonJacobi.HopfLaxSemiconcavity`

## Prerequisites

### Used in the statement

- [[Hopf-Lax-Function]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `abs_nonneg`, `add_zero`, `div_one`, `half_pos`, `inv_nonneg`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_le_abs`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `zero_add`
- Mathlib.Analysis (8): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `dist_eq_norm`, `dist_zero_right`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.subset_univ`
- Mathlib.Order (14): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `LE.le.trans`, `LT.lt.le`, `ciInf_le`, `exists_lt_of_ciInf_lt`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `ne_of_gt`
- Mathlib.Topology (3): `ContinuousOn.mono`, `LipschitzWith.dist_le_mul`, `isOpen_univ`

The proof also uses 296 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
