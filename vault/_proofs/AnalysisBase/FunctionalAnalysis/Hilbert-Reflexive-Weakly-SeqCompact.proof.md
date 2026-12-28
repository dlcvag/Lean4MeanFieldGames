---
note: "Hilbert-Reflexive-Weakly-SeqCompact"
lean_digest: "sha256:da5b881421f91ada9d48d01e6a4e7d637b6da3db36408cae4442cf1c21fdbc45"
---

<!-- generated:start -->
# Proof of Reflexivity, Weak Sequential Completeness, and Weak Sequential Compactness in Hilbert Spaces

The record of the Lean proof of [[Hilbert-Reflexive-Weakly-SeqCompact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.hilbert_reflexive_and_weakly_seqCompact_iff`, in `AnalysisBase.FunctionalAnalysis.SeparableHilbert`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Mathlib-Uniform-Convex-Space]]
- [[Notation]]

## Theorems used in the proof

- [[Eberlein-Smulian-Sequential]]
- [[Hilbert-Uniformly-Convex-Reflexive]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `IsScalarTower.restrictScalars`, `exists_nat_gt`, `map_add`, `map_mul`, `mul_le_mul_of_nonneg_right`, `starRingEnd_self_apply`
- Mathlib.Analysis (14): `ContinuousLinearMap.le_opNorm`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometry.norm_map`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.norm_map`, `RCLike.continuous_ofReal`, `RCLike.norm_conj`, `RCLike.re_add_im`, `banach_steinhaus`, `continuous_norm`, `ext_inner_left`, `inner_conj_symm`, `isBounded_iff_forall_norm_le`, `norm_nonneg`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.range_subset_iff`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LE.le.trans`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `le_max_left`
- Mathlib.Topology (10): `Bornology.IsBounded.subset`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `Filter.Tendsto.add`, `Filter.Tendsto.const_smul`, `Filter.Tendsto.mul_const`, `Metric.isBounded_range_of_tendsto`, `cauchySeq_tendsto_of_complete`, `le_of_tendsto`, `tendsto_nhds_unique`

The proof also uses 231 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
