---
note: "Global-Cauchy-Lipschitz"
lean_digest: "sha256:4444b531e1492684ee2c5a24fbdad198758ee83c759cca57cd5d0a82ead93057"
---

<!-- generated:start -->
# Proof of Global Cauchy–Lipschitz–Picard theorem in a Banach space

The record of the Lean proof of [[Global-Cauchy-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.exists_unique_global_cauchy_lipschitz`, in `AnalysisBase.TimeSpaces.CauchyLipschitz`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Lipschitz-Flow-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `CharP.cast_eq_zero`, `Nat.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `add_le_add`, `add_sub_cancel_left`, `div_lt_iff₀`, `div_one`, `inv_pos`, `inv_pos_of_pos`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (18): `HasDerivWithinAt.congr_of_mem`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.continuousOn`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.differentiableWithinAt`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.union`, `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, `IsPicardLindelof.of_time_independent`, `LipschitzWith.norm_sub_le`, `ODE_solution_unique`, `contDiffOn_one_iff_derivWithin`, `dist_eq_norm`, `norm_le_norm_sub_add`, `norm_le_zero_iff`, `norm_zero`, `uniqueDiffOn_Ici`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (5): `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (17): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Icc_right`, `Set.Icc_union_Icc_eq_Icc`, `Set.Ici_inter_Iio`, `Set.Ico_subset_Icc_self`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_trichotomy`, `max_eq_left`, `ne_of_gt`
- Mathlib.Topology (7): `Continuous.comp_continuousOn`, `ContinuousOn.congr`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `LipschitzWith.continuous`, `LipschitzWith.lipschitzOnWith`, `inter_mem_nhdsWithin`

The proof also uses 273 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
