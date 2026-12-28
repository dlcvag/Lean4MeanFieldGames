---
note: "Rectangle-Integration-By-Parts-Zero-Boundary"
lean_digest: "sha256:2c7f313fedea7774bc333eb240051aecc32693a269a9aa721c276b9e20f0b50a"
---

<!-- generated:start -->
# Proof of Integration by parts on a rectangle for functions vanishing on the boundary

The record of the Lean proof of [[Rectangle-Integration-By-Parts-Zero-Boundary]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_frontier_eq`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_weak_zero_boundary_fst`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_weak_zero_boundary_snd`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_zero_boundary_fst`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_zero_boundary_snd`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_self_fst`, in `AnalysisBase.Domains.RectangleParts`
- `AnalysisBase.Domains.rect_ibp_self_snd`, in `AnalysisBase.Domains.RectangleParts`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]
- [[Rectangle-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_zero`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (1): `ContDiffOn.continuousOn`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.prod_mono`
- Mathlib.MeasureTheory (6): `ContinuousOn.integrableOn_compact`, `IsOpen.measurableSet`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.setIntegral_congr_fun`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_zero`
- Mathlib.Order (5): `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `le_rfl`, `lt_irrefl`
- Mathlib.Topology (9): `IsClosed.closure_eq`, `IsClosed.prod`, `IsCompact.prod`, `IsOpen.prod`, `frontier.eq_1`, `interior_Icc`, `interior_prod_eq`, `isClosed_Icc`, `isOpen_Ioo`

The proof also uses 206 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
