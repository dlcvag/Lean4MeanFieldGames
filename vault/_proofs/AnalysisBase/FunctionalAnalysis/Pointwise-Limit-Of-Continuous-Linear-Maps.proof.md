---
note: "Pointwise-Limit-Of-Continuous-Linear-Maps"
lean_digest: "sha256:fa4d2e697f2def1f4512e0c918aa56599e58685fad80606fbba6c918d46463fb"
---

<!-- generated:start -->
# Proof of Pointwise Limit of Continuous Linear Maps

The record of the Lean proof of [[Pointwise-Limit-Of-Continuous-Linear-Maps]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_continuousLinearMap_of_tendsto_pointwise`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `div_le_iff₀`, `div_nonneg`, `map_add`, `map_zero`
- Mathlib.Analysis (8): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Filter.Tendsto.norm`, `banach_steinhaus`, `dist_zero_right`, `norm_eq_zero`, `norm_nonneg`, `norm_zero`
- Mathlib.Data (2): `Finset.le_sup`, `Finset.mem_range`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (10): `Filter.Eventually.of_forall`, `Filter.IsBounded.isCobounded_ge`, `Filter.eventually_atTop`, `Filter.eventually_map`, `Filter.le_liminf_of_le`, `Filter.liminf_le_liminf`, `eq_or_lt_of_le`, `le_max_left`, `le_max_right`, `le_trans`
- Mathlib.Topology (7): `Filter.Tendsto.add`, `Filter.Tendsto.const_smul`, `Filter.Tendsto.div_const`, `Filter.Tendsto.isBoundedUnder_le`, `Filter.Tendsto.liminf_eq`, `Metric.isBounded_iff_subset_closedBall`, `tendsto_nhds_unique`

The proof also uses 182 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
