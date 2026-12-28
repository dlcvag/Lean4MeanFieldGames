---
note: "ABGU-Theorem-Uniqueness-MFP"
lean_digest: "sha256:915eddb2c50e70ac5a6234684013bd83148f687daf179f9112f171aecf93d326"
---

<!-- generated:start -->
# Proof of Uniqueness for the ranking planning problem (Corollary 1.3)

The record of the Lean proof of [[ABGU-Theorem-Uniqueness-MFP]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `RankingMFPChallenge.Theorems.uniqueness_mfp`, in `Papers.AlmadehBakaryanGomesUcer2026.UniquenessMFP`

## Prerequisites

### Used in the statement

- [[ABGU-Boundary-Data]]
- [[ABGU-Rectangle]]
- [[ABGU-Partial-Derivatives]]
- [[ABGU-Classical-Solution]]
- [[ABGU-Hamiltonian-Assumption]]

### Used only in the proof

- [[Notation]]
- [[ABGU-Lagrangian]]
- [[ABGU-Perspective-Function]]
- [[ABGU-Reference-Potential]]
- [[ABGU-Classical-Potential]]
- [[ABGU-Reconstructed-Value]]

## Theorems used in the proof

- [[ABGU-Theorem-Linking-MFP-To-Potential]]
- [[ABGU-Theorem-Uniqueness-Associated]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_le_one`
- Mathlib.Analysis (5): `ContDiffOn.sub`, `HasDerivAt.congr_simp`, `contDiffOn_const`, `fderivWithin_congr`, `fderivWithin_sub_const`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `intervalIntegral.integral_congr`
- Mathlib.Order (3): `LE.le.trans`, `Set.uIcc_of_le`, `le_rfl`

The proof also uses 148 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
