---
note: "Clipped-Hamilton-Jacobi-Source-Preserves-Half-Line-Conjugate"
lean_digest: "sha256:12c59d5eccf540b85d10ebe87dbd3c26c9cf96f0d09ba8caf84db5b84b6cb5e7"
---

<!-- generated:start -->
# Proof of Clipped Hamilton-Jacobi source preserves half-line conjugate

The record of the Lean proof of [[Clipped-Hamilton-Jacobi-Source-Preserves-Half-Line-Conjugate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling`, in `MFG.Potential.Defect`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

- [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `add_zero`, `div_le_iff₀`, `le_div_iff₀`, `mul_nonneg_of_nonpos_of_nonpos`, `smul_apply`, `sub_pos`, `sub_self`, `zero_sub`
- Mathlib.Analysis (8): `ConvexOn.le_slope_of_hasDerivWithinAt`, `ConvexOn.slope_le_of_hasDerivWithinAt`, `HasDerivAt.deriv`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.hasDerivAt`, `StrictConvexOn.convexOn`, `StrictMonoOn.strictConvexOn_of_deriv`, `convex_Ici`
- Mathlib.Data (3): `EReal.coe_le_coe_iff`, `EReal.sub_top`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (12): `LT.lt.le`, `Set.mem_Ici`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_max_left`, `le_of_not_ge`, `le_of_not_gt`, `le_rfl`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`
- Mathlib.Topology (2): `Ici_mem_nhds`, `interior_Ici`

The proof also uses 215 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
