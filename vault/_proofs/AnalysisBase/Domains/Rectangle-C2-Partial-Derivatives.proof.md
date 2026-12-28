---
note: "Rectangle-C2-Partial-Derivatives"
lean_digest: "sha256:d6ee30019ee80d6db6cce0b7d7543a850edd861a8cbae267c5881e959de5db8e"
---

<!-- generated:start -->
# Proof of Second partial derivatives on a closed rectangle

The record of the Lean proof of [[Rectangle-C2-Partial-Derivatives]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_contDiffOn_partials`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_mixed_partials_symm`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_contDiffOn_two_of_partials`, in `AnalysisBase.Domains.RectangleCalculus`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_zero`, `mul_one`, `one_ne_zero`, `smul_apply`, `smul_zero`, `zero_add`
- Mathlib.Analysis (13): `ContDiffOn.add`, `ContDiffOn.clm_apply`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderivWithin`, `ContDiffOn.smul`, `ContDiffWithinAt.isSymmSndFDerivWithinAt`, `IsSymmSndFDerivWithinAt.eq`, `contDiffOn_const`, `contDiffOn_succ_iff_fderivWithin`, `differentiableWithinAt_const`, `fderivWithin_clm_apply`, `fderivWithin_const_apply`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.Order (1): `LT.lt.ne`
- Mathlib.Topology (9): `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `closure_Ioo`, `closure_prod_eq`, `interior_Icc`, `interior_prod_eq`

The proof also uses 176 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
