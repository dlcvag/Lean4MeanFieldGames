---
note: "Rectangle-Potential"
lean_digest: "sha256:0580320162ba6099f08713a3b8c35a5705f90ffd056f24cefb20e9bdbd54b615"
---

<!-- generated:start -->
# Proof of The explicit potential of a closed C¹ vector field on a rectangle

The record of the Lean proof of [[Rectangle-Potential]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_potential_c1_and_partials`, in `AnalysisBase.Domains.RectanglePotential`
- `AnalysisBase.Domains.rect_potential_contDiffOn_two`, in `AnalysisBase.Domains.RectanglePotential`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]
- [[Rectangle-C2-Partial-Derivatives]]
- [[Rectangle-Parametric-Integrals]]
- [[Rectangle-Slice-FTC]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_apply`, `add_zero`, `one_ne_zero`
- Mathlib.Analysis (12): `ContDiff.contDiffOn`, `ContDiff.prodMk`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.differentiableOn`, `HasDerivWithinAt.derivWithin`, `contDiff_const`, `contDiff_fst`, `fderivWithin_add`, `hasDerivWithinAt_const`, `uniqueDiffOn_Icc`
- Mathlib.Data (1): `Set.prod_mono`
- Mathlib.MeasureTheory (3): `intervalIntegral.integral_congr`, `intervalIntegral.integral_same`, `intervalIntegral.integral_zero`
- Mathlib.Order (6): `LT.lt.le`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.uIcc_subset_Icc`, `le_refl`
- Mathlib.Topology (3): `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_prod_eq`

The proof also uses 159 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
