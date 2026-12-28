---
note: "WeakStar-Strong-Pairing"
lean_digest: "sha256:bbb12d813fb5d2042a68fb9739872a83bbe7c324eea96fb7b6fb2f0967e7f4f7"
---

<!-- generated:start -->
# Proof of Pairing a weak-* limit with a strong limit

The record of the Lean proof of [[WeakStar-Strong-Pairing]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.tendsto_apply_of_weakStar_tendsto_of_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[WeakStar-Limit-Bounded]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `map_sub`, `mul_le_mul_of_nonneg_right`, `sub_add_cancel`, `zero_add`
- Mathlib.Analysis (5): `ContinuousLinearMap.le_opNorm`, `isBounded_iff_forall_norm_le`, `norm_nonneg`, `squeeze_zero_norm`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Order (2): `LE.le.trans`, `le_max_left`
- Mathlib.Topology (2): `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`

The proof also uses 64 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
