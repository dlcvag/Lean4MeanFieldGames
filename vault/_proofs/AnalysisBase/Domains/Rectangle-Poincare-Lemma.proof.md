---
note: "Rectangle-Poincare-Lemma"
lean_digest: "sha256:8f13513e5f297916a13e930ed882dc4af598b6504dd59317dd013336f66088ad"
---

<!-- generated:start -->
# Proof of Poincaré lemma on a closed rectangle

The record of the Lean proof of [[Rectangle-Poincare-Lemma]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_poincare_lemma`, in `AnalysisBase.Domains.RectanglePotential`
- `AnalysisBase.Domains.rect_potential_unique_up_to_const`, in `AnalysisBase.Domains.RectanglePotential`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]
- [[Rectangle-Const-Of-Zero-Partials]]
- [[Rectangle-Potential]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `neg_eq_zero`, `one_ne_zero`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (3): `ContDiffOn.differentiableOn`, `ContDiffOn.sub`, `fderivWithin_sub`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (3): `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`

The proof also uses 134 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
