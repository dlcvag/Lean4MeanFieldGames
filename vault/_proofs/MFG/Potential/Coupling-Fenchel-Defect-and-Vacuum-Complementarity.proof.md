---
note: "Coupling-Fenchel-Defect-and-Vacuum-Complementarity"
lean_digest: "sha256:90705c2717c092763d8fcde334ab0ab63cfd7ad53ed86a44c15708aef58e6c3d"
---

<!-- generated:start -->
# Proof of Coupling Fenchel defect and vacuum complementarity

The record of the Lean proof of [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff`, in `MFG.Potential.Defect`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `add_zero`, `div_le_iff₀`, `le_div_iff₀`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`
- Mathlib.Analysis (14): `ConvexOn.le_slope_of_hasDerivWithinAt`, `ConvexOn.slope_le_of_hasDerivWithinAt`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.sub`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono`, `IsLocalMax.hasDerivAt_eq_zero`, `StrictConvexOn.convexOn`, `StrictMonoOn.strictConvexOn_of_deriv`, `convex_Ici`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope'`
- Mathlib.Data (6): `EReal.coe_le_coe_iff`, `EReal.coe_ne_bot`, `EReal.sub_top`, `EReal.toReal_coe`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (14): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LT.lt.le`, `Set.Ioi_subset_Ici_self`, `Set.mem_Ici`, `Set.self_notMem_Ioi`, `iSup_le`, `le_bot_iff`, `le_iSup_of_le`, `le_of_not_gt`, `le_rfl`, `lt_irrefl`, `lt_trichotomy`
- Mathlib.Topology (5): `Ici_mem_nhds`, `IsMaxOn.isLocalMax`, `ge_of_tendsto`, `interior_Ici`, `self_mem_nhdsWithin`

The proof also uses 226 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
