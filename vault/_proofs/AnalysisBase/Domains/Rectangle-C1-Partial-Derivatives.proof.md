---
note: "Rectangle-C1-Partial-Derivatives"
lean_digest: "sha256:908027f1f205f997d0d776cb44fe148c6b4aaf59ea0c2cae814c57a3c57eb94c"
---

<!-- generated:start -->
# Proof of Partial derivatives of a C¹ function on a closed rectangle

The record of the Lean proof of [[Rectangle-C1-Partial-Derivatives]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_uniqueDiffOn`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_continuousOn_partials`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_hasDerivWithinAt_slices`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_hasDerivAt_interior`, in `AnalysisBase.Domains.RectangleCalculus`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `one_ne_zero`
- Mathlib.Analysis (14): `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.deriv`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.prodMk`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `UniqueDiffOn.prod`, `fderivWithin_of_mem_nhds`, `hasDerivWithinAt_const`, `hasDerivWithinAt_id`, `uniqueDiffOn_Icc`
- Mathlib.Order (2): `Set.Ioo_subset_Icc_self`, `le_rfl`
- Mathlib.Topology (3): `Icc_mem_nhds`, `continuousOn_const`, `prod_mem_nhds`

The proof also uses 98 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
