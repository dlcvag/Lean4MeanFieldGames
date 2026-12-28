---
note: "Rellich-Kondrachov-Lq-Lipschitz-Domain"
lean_digest: "sha256:8cdefb61ce62ecc4050273aaf010c2d77b8c410f92e878b1ff9f44b7ce60aa98"
---

<!-- generated:start -->
# Proof of Rellich–Kondrachov compactness $W^{1,p}(\Omega)\to L^q(\Omega)$, $q<\infty$, on a bounded Lipschitz domain

The record of the Lean proof of [[Rellich-Kondrachov-Lq-Lipschitz-Domain]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_isCompactOperator_value_lp`, in `AnalysisBase.Sobolev.BrezisRellich`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Lipschitz-Domain-Rellich]]
- [[Lp-Intermediate-Convergence-Sub]]
- [[Sobolev-Embedding-Lq-Lipschitz-Domain]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Pi.add_apply`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `RingHom.id_apply`, `div_pos`, `half_lt_self`, `half_pos`, `inv_inv`, `map_add`, `map_sub`, `mul_comm`, `mul_le_mul_right`, `one_div`, `one_div_le_one_div_of_le`, `one_pos`, `pos_iff_ne_zero`, `sub_nonneg`, `sub_zero`, `tsub_eq_zero_of_le`, `tsub_le_iff_right`, `zero_le`
- Mathlib.Analysis (11): `ENNReal.rpow_ne_top_of_nonneg`, `IsCompactOperator.clm_comp`, `dist_eq_norm`, `dist_zero_right`, `enorm_lt_top`, `enorm_ne_top`, `isCompactOperator_iff_isCompact_closure_image_closedBall`, `norm_sub_le`, `ofReal_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `toReal_enorm`
- Mathlib.Basic (17): `ENNReal.inv_lt_inv`, `ENNReal.inv_ne_top`, `ENNReal.inv_ne_zero`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.sub_lt_of_lt_add`, `ENNReal.toReal_lt_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.image`, `Set.exists_subset_image_finite_and`, `Set.mem_iUnion₂`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (12): `Bornology.IsBounded.measure_lt_top`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`, `MeasureTheory.measure_ne_top`
- Mathlib.Order (19): `Filter.Eventually.exists`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.ne_top`, `Ne.lt_top`, `Set.mem_iUnion`, `exists_between`, `le_of_not_gt`, `le_or_gt`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `ne_top_of_le_ne_top`, `not_le`
- Mathlib.Topology (14): `ENNReal.tendsto_ofReal`, `IsClosed.isComplete`, `IsCompact.totallyBounded`, `Metric.finite_approx_of_totallyBounded`, `Metric.mem_ball`, `Metric.totallyBounded_iff`, `TotallyBounded.closure`, `TotallyBounded.subset`, `gt_mem_nhds`, `isClosed_closure`, `isCompact_iff_totallyBounded_isComplete`, `subset_closure`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 331 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
