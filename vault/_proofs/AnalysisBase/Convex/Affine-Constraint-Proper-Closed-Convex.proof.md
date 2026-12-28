---
note: "Affine-Constraint-Proper-Closed-Convex"
lean_digest: "sha256:faacf7325c9b8571644560f394984c069b6e460780a5386aa6efd4b823b7600d"
---

<!-- generated:start -->
# Proof of Properness, closedness, and convexity of an affine constraint

The record of the Lean proof of [[Affine-Constraint-Proper-Closed-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.affine_constraint_proper_closed_convex`, in `AnalysisBase.Convex.AffineConstraint`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Submodule.add_mem`, `Submodule.smul_mem`, `add_smul`, `one_smul`, `smul_sub`, `sub_add_sub_comm`, `sub_self`
- Mathlib.Analysis (3): `ConvexOn.add_const`, `ConvexOn.congr`, `LinearMap.convexOn`
- Mathlib.Data (3): `EReal.coe_lt_top`, `EReal.toReal_coe`, `Set.ext`
- Mathlib.Order (2): `Set.Iic_top`, `lt_self_iff_false`
- Mathlib.Topology (10): `Continuous.add`, `Continuous.comp`, `Continuous.sub`, `IsClosed.inter`, `IsClosed.preimage`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_id`, `isClosed_Iic`, `lowerSemicontinuous_iff_isClosed_preimage`

The proof also uses 107 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
