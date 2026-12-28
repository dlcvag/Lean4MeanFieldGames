---
note: "Subgradient-Field-Gradient"
lean_digest: "sha256:67940c4181eb4e0a7904412c65110abdc5e4da2e9e1f4e29b2ab2d743d902a6a"
---

<!-- generated:start -->
# Proof of A continuous field of subgradients is a gradient

The record of the Lean proof of [[Subgradient-Field-Gradient]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`, in `AnalysisBase.Convex.Subgradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `abs_of_nonneg`, `mul_le_mul_of_nonneg_right`, `neg_sub`, `sub_self`
- Mathlib.Analysis (9): `Asymptotics.isLittleO_iff`, `Real.norm_eq_abs`, `continuous_norm`, `hasFDerivAt_iff_isLittleO`, `inner_neg_right`, `inner_sub_left`, `norm_nonneg`, `norm_zero`, `real_inner_le_norm`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (7): `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`
- Mathlib.Topology (4): `Continuous.tendsto`, `Filter.Tendsto.sub`, `eventually_lt_nhds`, `tendsto_const_nhds`

The proof also uses 133 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
