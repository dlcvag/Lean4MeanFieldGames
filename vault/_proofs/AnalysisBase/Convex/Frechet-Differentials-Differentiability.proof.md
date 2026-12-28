---
note: "Frechet-Differentials-Differentiability"
lean_digest: "sha256:73f54f1ff480debd1d3a0a6aceb29f8d69412ffdd8c285bee57250509e9cd582"
---

<!-- generated:start -->
# Proof of Both Fréchet differentials are nonempty exactly at points of differentiability

The record of the Lean proof of [[Frechet-Differentials-Differentiability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt`, in `AnalysisBase.Convex.FrechetDifferentials`
- `AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient`, in `AnalysisBase.Convex.FrechetDifferentials`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_le`, `abs_of_pos`, `div_pos`, `half_pos`, `map_neg`, `mul_pos`, `neg_inj`, `neg_neg`, `sub_eq_zero`, `zero_smul`
- Mathlib.Analysis (14): `Asymptotics.IsLittleO.def`, `Asymptotics.isLittleO_iff`, `DifferentiableAt.hasGradientAt`, `HasFDerivAt.neg`, `HasGradientAt.differentiableAt`, `HasGradientAtFilter.eq_1`, `Real.norm_eq_abs`, `hasGradientAt_iff_isLittleO_nhds_zero`, `inner_neg_left`, `inner_smul_right`, `inner_sub_left`, `norm_pos_iff`, `norm_smul`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_singleton`, `Set.mem_singleton_iff`
- Mathlib.Order (7): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_gt`
- Mathlib.Topology (6): `Continuous.smul`, `Continuous.tendsto`, `continuous_const`, `continuous_id`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`

The proof also uses 246 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
