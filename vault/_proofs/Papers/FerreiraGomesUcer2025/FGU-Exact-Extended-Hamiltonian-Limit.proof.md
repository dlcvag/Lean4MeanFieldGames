---
note: "FGU-Exact-Extended-Hamiltonian-Limit"
lean_digest: "sha256:d4c51c0dbfb16b0deb75460e202cc8812d38be2caba517f028e52b34e6f9214f"
---

<!-- generated:start -->
# Proof of The Hamiltonian has a limit at zero density

The record of the Lean proof of [[FGU-Exact-Extended-Hamiltonian-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `StationaryMFGExact.tendsto_extendedH`, in `Papers.FerreiraGomesUcer2025.Exact.ZeroDensity`

## Prerequisites

### Used in the statement

- [[FGU-Exact-Torus]]
- [[Mathlib-Measure-Prod]]
- [[FGU-Exact-Monotone-Hamiltonian]]
- [[FGU-Exact-Zero-Density]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_zero`, `mul_pos_of_neg_of_neg`, `sub_self`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.Nonempty.image`, `Set.mem_image_of_mem`, `dotProduct_zero`
- Mathlib.Order (16): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `Set.nonempty_Ioi`, `WithTop.coe_lt_coe`, `exists_lt_of_lt_csSup`, `le_csSup`, `le_of_not_gt`, `le_rfl`, `not_bddAbove_iff`, `not_top_lt`
- Mathlib.Topology (5): `Continuous.tendsto`, `Ioo_mem_nhdsGT`, `WithTop.continuous_coe`, `self_mem_nhdsWithin`, `tendsto_order`

The proof also uses 165 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
