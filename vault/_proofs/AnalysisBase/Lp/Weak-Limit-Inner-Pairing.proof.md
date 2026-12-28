---
note: "Weak-Limit-Inner-Pairing"
lean_digest: "sha256:6574cffda7f895fc554e08c4ae56b51f222313abfda2f1df93f200a6edbb5b59"
---

<!-- generated:start -->
# Proof of Inner-product pairing of a weakly convergent sequence in Lp

The record of the Lean proof of [[Weak-Limit-Inner-Pairing]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_inner_pairing_of_weak`, in `AnalysisBase.Lp.WeakLimitPairings`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `real_inner_comm`
- Mathlib.MeasureTheory (3): `ContinuousLinearMap.lpPairing_eq_integral`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`

The proof also uses 90 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
