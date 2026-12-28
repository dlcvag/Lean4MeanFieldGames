---
note: "Box-Integration-By-Parts-Zero-Boundary"
lean_digest: "sha256:b86c06bc01bf069047ff12421f9b37d17fe95fe5d4af58e66dc5d710b731759f"
---

<!-- generated:start -->
# Proof of Integration by parts on a box with zero boundary values

The record of the Lean proof of [[Box-Integration-By-Parts-Zero-Boundary]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_integration_by_parts_zero_boundary`, in `AnalysisBase.Domains.BoxIntegrationByParts`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Pi.zero_def`, `add_zero`, `sub_self`
- Mathlib.Data (5): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Set.finite_univ`, `Set.mem_univ`
- Mathlib.MeasureTheory (3): `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `measurableSet_Icc`
- Mathlib.Order (3): `Set.pi_univ_Icc`, `le_rfl`, `lt_irrefl`
- Mathlib.Topology (5): `IsClosed.closure_eq`, `frontier.eq_1`, `interior_Icc`, `interior_pi_set`, `isClosed_Icc`

The proof also uses 108 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
