---
note: "WeakStar-Norm-LSC"
lean_digest: "sha256:4c55bff6d1df348a48d40fa8b9543cbe656fc894448ad96b59d19fc42feca5f6"
---

<!-- generated:start -->
# Proof of The dual norm is weak-* lower semicontinuous

The record of the Lean proof of [[WeakStar-Norm-LSC]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakStar_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakConvergence`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[WeakStar-Limit-Bounded]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `div_le_iff₀`, `le_of_mul_le_mul_right`, `lt_div_iff₀`, `map_zero`
- Mathlib.Analysis (7): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Filter.Tendsto.norm`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_nonneg`, `norm_zero`
- Mathlib.Order (11): `Filter.Eventually.of_forall`, `Filter.IsBounded.isCobounded_ge`, `Filter.Tendsto.eventually`, `Filter.eventually_map`, `Filter.le_liminf_of_le`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `eq_or_lt_of_le`, `le_of_forall_lt_imp_le_of_dense`
- Mathlib.Topology (1): `eventually_gt_nhds`

The proof also uses 101 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
