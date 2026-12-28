---
note: "Rectangle-Const-Of-Zero-Partials"
lean_digest: "sha256:1ab81c8c9332ca5f6525fcf97771d937c6780b4be86a0f424cdc1f6808df4d21"
---

<!-- generated:start -->
# Proof of A C¹ function with vanishing partial derivatives on a rectangle is constant

The record of the Lean proof of [[Rectangle-Const-Of-Zero-Partials]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_is_const_of_partials_eq_zero`, in `AnalysisBase.Domains.RectangleCalculus`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `add_zero`, `mul_one`, `one_ne_zero`, `smul_apply`, `smul_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (4): `ContDiffOn.differentiableOn`, `Convex.is_const_of_fderivWithin_eq_zero`, `Convex.prod`, `convex_Icc`
- Mathlib.Data (1): `Set.prod_mono`
- Mathlib.Order (3): `Eq.subset`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`
- Mathlib.Topology (7): `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_prod_eq`, `continuousOn_const`

The proof also uses 117 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
