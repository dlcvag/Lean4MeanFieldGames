---
note: "W1p0-Domination"
lean_digest: "sha256:8b12e0d21fdb54dce33356126fe9273d148c449df5e16059e3bd734d15d5c898"
---

<!-- generated:start -->
# Proof of Domination in W^{1,p}_0

The record of the Lean proof of [[W1p0-Domination]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.mem_w1p0Submodule_of_abs_le`, in `AnalysisBase.Sobolev.BoundaryInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_nonneg`, `le_abs_self`, `neg_le_abs`, `neg_nonneg`, `neg_nonpos`, `neg_one_smul`, `sub_eq_add_neg`, `sub_nonpos`, `sub_self`, `sub_zero`
- Mathlib.Analysis (2): `TestFunction.hasCompactSupport`, `TestFunction.tsupport_subset`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.Lp.ext`
- Mathlib.Order (11): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_max_right`, `le_refl`, `le_total`, `le_trans`, `max_eq_left`, `max_eq_right`, `max_le`, `max_self`
- Mathlib.Topology (6): `ClosedSubmodule.isClosed`, `Continuous.comp`, `Continuous.sub`, `IsClosed.preimage`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`
- TauCeti.Analysis (9): `TauCeti.W1p.continuous_posPartAbove`, `TauCeti.W1p.ext_value`, `TauCeti.W1p.mem_w1p0Submodule_of_isCompact`, `TauCeti.W1p.value_neg_ae`, `TauCeti.W1p.value_ofTestFunctionₗ`, `TauCeti.W1p.value_posPartAbove_ae`, `TauCeti.W1p.value_sub_ae`, `TauCeti.testFunctionLp_apply_ae`, `TauCeti.w1p0Submodule_subset_of_isClosed`

The proof also uses 181 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
