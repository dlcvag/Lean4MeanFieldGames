---
note: "Box-Poisson-Weak-Formulation"
lean_digest: "sha256:75ccf75f5d9bb6562254e279b6ea041c35f76b41c9c6765436c4645c3abafd27"
---

<!-- generated:start -->
# Proof of Classical-to-weak Poisson identity on a box

The record of the Lean proof of [[Box-Poisson-Weak-Formulation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_poisson_weak_formulation`, in `AnalysisBase.Domains.BoxGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Green-First-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.sum_eq_zero`, `Pi.zero_def`, `add_zero`, `sub_self`
- Mathlib.Data (5): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Set.finite_univ`, `Set.mem_univ`
- Mathlib.MeasureTheory (4): `MeasureTheory.integral_neg`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `measurableSet_Icc`
- Mathlib.Order (3): `Set.pi_univ_Icc`, `le_rfl`, `lt_irrefl`
- Mathlib.Topology (5): `IsClosed.closure_eq`, `frontier.eq_1`, `interior_Icc`, `interior_pi_set`, `isClosed_Icc`

The proof also uses 153 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
