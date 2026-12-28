---
note: "Separable-Hilbert-Isometric-L2-Ioo"
lean_digest: "sha256:b688137815723d777dde3bb62983bc193aebf24501ea66038cec57c64832a6c9"
---

<!-- generated:start -->
# Proof of Infinite-Dimensional Separable Hilbert Spaces Are Isometric to $L^2(0, 1)$

The record of the Lean proof of [[Separable-Hilbert-Isometric-L2-Ioo]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.nonempty_linearIsometryEquiv_L2_Ioo`, in `AnalysisBase.FunctionalAnalysis.SeparableHilbert`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Finset.sum_eq_single`, `Right.add_pos_of_nonneg_of_pos`, `algebraMap.coe_zero`, `div_le_one_of_le₀`, `div_pos`, `map_zero`, `mul_eq_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_le_one_div_of_le`, `one_div_lt_one_div_of_lt`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_zero`
- Mathlib.Analysis (10): `HilbertBasis.dense_span`, `HilbertBasis.orthonormal`, `Orthonormal.comp`, `dist_eq_norm`, `exists_hilbertBasis`, `inner_smul_right`, `inner_sum`, `inner_zero_right`, `norm_nonneg`, `norm_sub_sq`
- Mathlib.Basic (5): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_lt_top`, `ENNReal.toReal_ofReal`, `not_finite`, `not_infinite_iff_finite`
- Mathlib.Data (12): `Function.Surjective.range_comp`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.MapsTo.countable_of_injOn`, `Set.ext`, `Set.finite_range`, `Set.inter_eq_left`, `Set.inter_self`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`
- Mathlib.LinearAlgebra (4): `FiniteDimensional.span_of_finite`, `LinearEquiv.finiteDimensional`, `LinearIndependent.finite`, `linearIndependent_iff'`
- Mathlib.Logic (2): `Equiv.injective`, `Equiv.surjective`
- Mathlib.MeasureTheory (8): `MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.measureReal_def`, `MeasureTheory.measureReal_empty`, `MeasureTheory.measure_ne_top`, `Real.volume_Ioo`, `measurableSet_Ioo`
- Mathlib.Order (11): `Eq.ge`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_Ioo`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `lt_trans`, `not_lt`
- Mathlib.Topology (6): `Dense.exists_dist_lt`, `IsClosed.submodule_topologicalClosure_eq`, `Submodule.closed_of_finiteDimensional`, `TopologicalSpace.exists_countable_dense`, `dist_comm`, `dist_triangle`

The proof also uses 395 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
