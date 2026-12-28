---
note: "Contraction-Semigroup-Differential-Properties"
lean_digest: "sha256:1702a4a28953d903e9557502188b6bad6afd3ba5d08cd2b579cea35056a121b3"
---

<!-- generated:start -->
# Proof of Differential properties of contraction semigroups

The record of the Lean proof of [[Contraction-Semigroup-Differential-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.contractionSemigroup_differential_properties`, in `AnalysisBase.TimeSpaces.ContractionSemigroup`

## Prerequisites

### Used in the statement

- [[C0-Semigroup]]
- [[Contraction-Semigroup]]
- [[Semigroup-Generator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `add_comm`, `add_le_add`, `add_sub_cancel`, `add_zero`, `inv_neg`, `map_sub`, `mul_le_mul_of_nonneg_right`, `neg_smul`, `neg_sub`, `one_mul`, `smul_neg`, `sub_add_cancel`, `sub_add_sub_cancel`, `sub_pos`, `sub_self`, `zero_add`
- Mathlib.Analysis (6): `ContinuousLinearMap.le_opNorm`, `hasDerivAt_iff_tendsto_slope_left_right`, `norm_add_le`, `norm_nonneg`, `tendsto_norm_zero`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Data (1): `Set.inter_comm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `LinearPMap.mem_graph`, `LinearPMap.mem_graph_iff`, `slope_def_module`
- Mathlib.Order (11): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Ioi_inter_Iio`, `le_rfl`
- Mathlib.Topology (17): `Continuous.fun_sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `Filter.Tendsto.add_const`, `Filter.Tendsto.sub_const`, `Ici_mem_nhds`, `Ioi_mem_nhds`, `continuous_const`, `continuous_id'`, `eventually_nhdsWithin_of_forall`, `inter_mem_nhdsWithin`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `squeeze_zero'`, `tendsto_nhdsWithin_iff`

The proof also uses 140 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
