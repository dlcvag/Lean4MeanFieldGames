---
note: "Nemytskii-Mixed-Nonneg-Vec-Continuous"
lean_digest: "sha256:8b596eba95dc54890be765fb6e1ca9a52bed044ca5cec27f01334b2942c0b317"
---

<!-- generated:start -->
# Proof of Continuity of vector-valued two-exponent Nemytskii operators on nonnegative densities

The record of the Lean proof of [[Nemytskii-Mixed-Nonneg-Vec-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec`, in `AnalysisBase.Lp.NemytskiiMixed`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Nemytskii-Mixed-Vec-Continuous]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `abs_add_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_nonneg`, `le_abs_self`, `mul_le_mul_of_nonneg_left`
- Mathlib.Analysis (3): `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `norm_nonneg`
- Mathlib.MeasureTheory (2): `MeasureTheory.MemLp.abs`, `MeasureTheory.eLpNorm_congr_ae`
- Mathlib.Order (7): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `le_max_right`, `le_rfl`, `max_eq_left`, `max_le`
- Mathlib.Topology (6): `Continuous.max`, `Continuous.prodMk`, `ContinuousOn.comp_continuous`, `continuous_const`, `continuous_fst`, `continuous_snd`

The proof also uses 70 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
