---
note: "Monotone-Bounded-L1-Limit"
lean_digest: "sha256:af7df5adec93fed1b845fde4e94d420a245fc12c896341b35686586c035f37e5"
---

<!-- generated:start -->
# Proof of Monotone sequences bounded above by an integrable function converge in $L^1$

The record of the Lean proof of [[Monotone-Bounded-L1-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integrable_and_tendsto_L1_of_monotone`, in `AnalysisBase.Lp.MonotoneBoundedLimit`
- `AnalysisBase.Lp.exists_ae_tendsto_of_monotone_bddAbove`, in `AnalysisBase.Lp.MonotoneBoundedLimit`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `abs_abs`, `abs_le`, `abs_nonneg`, `abs_zero`, `le_abs_self`, `neg_abs_le`, `sub_self`
- Mathlib.Analysis (1): `Real.norm_eq_abs`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (9): `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.integral_zero`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_gt`
- Mathlib.Topology (5): `Filter.Tendsto.abs`, `Filter.Tendsto.sub_const`, `ge_of_tendsto'`, `le_of_tendsto'`, `tendsto_atTop_ciSup`

The proof also uses 153 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
