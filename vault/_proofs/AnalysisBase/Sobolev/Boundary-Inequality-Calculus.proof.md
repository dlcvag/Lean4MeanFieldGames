---
note: "Boundary-Inequality-Calculus"
lean_digest: "sha256:be01b5f9dcfa21d794891c7f99a2fc47976789dc7ea25b3e2886be96a64ecb11"
---

<!-- generated:start -->
# Proof of Calculus of boundary inequalities in the Sobolev sense

The record of the Lean proof of [[Boundary-Inequality-Calculus]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.BoundaryLEOn.of_ae_le`, in `AnalysisBase.Sobolev.BoundaryInequality`
- `AnalysisBase.Sobolev.BoundaryLEOn.add`, in `AnalysisBase.Sobolev.BoundaryInequality`
- `AnalysisBase.Sobolev.BoundaryLEOn.smul`, in `AnalysisBase.Sobolev.BoundaryInequality`
- `AnalysisBase.Sobolev.BoundaryLEOn.mono`, in `AnalysisBase.Sobolev.BoundaryInequality`
- `AnalysisBase.Sobolev.boundaryLEOn_of_subset`, in `AnalysisBase.Sobolev.BoundaryInequality`
- `AnalysisBase.Sobolev.boundaryLEOn_univ_iff`, in `AnalysisBase.Sobolev.BoundaryInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Inequality-Sobolev-Sense]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[W1p0-Domination]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `abs_of_nonneg`, `add_nonneg`, `map_zero`, `mul_add`, `mul_le_mul_of_nonneg_left`, `mul_max_of_nonneg`, `mul_nonneg`, `mul_sub`, `one_mul`, `smul_eq_mul`, `sub_le_sub_left`, `sub_le_sub_right`, `sub_zero`
- Mathlib.Analysis (6): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.mul`, `ContDiff.of_le`, `HasCompactSupport.fderiv`, `contDiff_const`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_range_self`, `Set.subset_univ`
- Mathlib.MeasureTheory (3): `Continuous.memLp_of_hasCompactSupport`, `IsOpen.measurableSet`, `MeasureTheory.ae_restrict_mem`
- Mathlib.Order (11): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `max_le`, `max_le_max`
- Mathlib.Topology (8): `Bornology.IsBounded.isCompact_closure`, `HasCompactSupport.comp_left`, `HasCompactSupport.mul_left`, `TopologicalSpace.Opens.isOpen`, `image_eq_zero_of_notMem_tsupport`, `interior_subset`, `isOpen_univ`, `subset_closure`
- TauCeti.Analysis (11): `ContDiff.exists_abs_le_and_norm_gradient_le`, `IsCompact.exists_contDiff_cutoff`, `IsCompact.exists_contDiff_cutoff_with_bounds`, `TauCeti.ContDiff.continuous_gradient`, `TauCeti.W1p.contDiffSMul_mem_w1p0Submodule`, `TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn`, `TauCeti.W1p.mem_w1p0Submodule_of_isCompact`, `TauCeti.W1p.value_add_ae`, `TauCeti.W1p.value_contDiffSMul_ae`, `TauCeti.W1p.value_posPartAbove_ae`, `TauCeti.W1p.value_smul_ae`

The proof also uses 262 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
