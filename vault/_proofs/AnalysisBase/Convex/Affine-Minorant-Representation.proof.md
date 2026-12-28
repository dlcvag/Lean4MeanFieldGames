---
note: "Affine-Minorant-Representation"
lean_digest: "sha256:80fac7078f29e82a7bae1959c3213e7cfc3613abca2ee4d42e9a6af92bf5aadb"
---

<!-- generated:start -->
# Proof of Representation by affine minorants

The record of the Lean proof of [[Affine-Minorant-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.affine_minorant_representation`, in `AnalysisBase.Convex.Biconjugation`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Fenchel-Moreau]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `lt_add_one`, `mul_nonneg_of_nonpos_of_nonpos`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (7): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_toReal`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_compl_iff`
- Mathlib.Order (9): `Equiv.iSup_comp`, `Filter.mem_of_superset`, `LT.lt.ne`, `LT.lt.trans`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `ne_bot_of_gt`, `not_le`
- Mathlib.Topology (6): `Iio_mem_nhds`, `IsOpen.mem_nhds`, `LowerSemicontinuous.isOpen_preimage`, `isOpen_compl_iff`, `isOpen_iff_mem_nhds`, `prod_mem_nhds`

The proof also uses 212 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
