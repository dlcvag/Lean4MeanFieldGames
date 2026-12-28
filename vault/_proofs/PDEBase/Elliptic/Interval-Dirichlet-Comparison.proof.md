---
note: "Interval-Dirichlet-Comparison"
lean_digest: "sha256:b502130854cc0748c5381865672836ea2c7cdf2e5fc6135f378a5e2f81a7ca37"
---

<!-- generated:start -->
# Proof of Comparison and $L^\infty$ bounds for the Dirichlet problem on an interval

The record of the Lean proof of [[Interval-Dirichlet-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_dirichlet_comparison`, in `PDEBase.Elliptic.IntervalDirichlet`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Interval-Dirichlet-Maximum-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `abs_le`, `abs_nonneg`, `le_abs_self`, `neg_abs_le`, `neg_nonpos`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_empty_iff_forall_notMem`
- Mathlib.MeasureTheory (2): `MeasureTheory.Measure.restrict_apply_univ`, `Real.volume_Ioo`
- Mathlib.Order (14): `Eq.le`, `Filter.mp_mem`, `Filter.univ_mem'`, `Set.compl_empty`, `le_max_left`, `le_max_right`, `le_min`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_right`

The proof also uses 143 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
