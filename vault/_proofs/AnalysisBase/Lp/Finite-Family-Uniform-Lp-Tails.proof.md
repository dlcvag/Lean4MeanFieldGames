---
note: "Finite-Family-Uniform-Lp-Tails"
lean_digest: "sha256:2960aaab537c98ed96ec75ce5c0a196530ed63159acb3d39dd2ee8e9283fe310"
---

<!-- generated:start -->
# Proof of Finite families have uniform $L^p$ tails

The record of the Lean proof of [[Finite-Family-Uniform-Lp-Tails]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.hasUniformLpTails_of_finite`, in `AnalysisBase.Lp.Tails`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Uniform-Lp-Tails]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `half_lt_self`, `half_pos`, `sub_zero`
- Mathlib.Basic (1): `ENNReal.ofReal_lt_ofReal_iff`
- Mathlib.Data (2): `Finite.exists_le`, `Nat.cast_one`
- Mathlib.MeasureTheory (7): `MeasurableSet.compl`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_mono_measure`, `measurableSet_closedBall`
- Mathlib.Order (5): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_max_left`, `lt_max_of_lt_right`
- Mathlib.Topology (5): `Bornology.IsBounded.subset_closedBall`, `HasCompactSupport.isCompact`, `IsCompact.isBounded`, `Metric.closedBall_subset_closedBall`, `image_eq_zero_of_notMem_tsupport`

The proof also uses 140 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
