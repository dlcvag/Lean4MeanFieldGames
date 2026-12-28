---
note: "Lipschitz-Domain-Trace-Maximum-Top"
lean_digest: "sha256:d5f55365d2d5e8815b981eee9d2dfd4282fa4c4ab21379950c3fb7cde21c5ccd"
---

<!-- generated:start -->
# Proof of The trace is bounded by the essential supremum at $p=\infty$

The record of the Lean proof of [[Lipschitz-Domain-Trace-Maximum-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.IsBoundaryTrace.ae_le_of_ae_le_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Trace-Definitions]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Lipschitz-Domain-Morrey]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `mul_nonneg`, `tsub_zero`
- Mathlib.Analysis (2): `Real.rpow_one`, `norm_nonneg`
- Mathlib.Basic (3): `ENNReal.div_top`, `ENNReal.natCast_lt_top`, `NNReal.coe_nonneg`
- Mathlib.Data (2): `Nat.cast_add`, `Nat.cast_one`
- Mathlib.MeasureTheory (6): `IsClosed.measurableSet`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.measure_mono_null`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`
- Mathlib.Topology (12): `Continuous.continuousOn`, `IsOpen.inter`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`, `TopologicalSpace.Opens.isOpen`, `continuousOn_iff'`, `frontier_subset_closure`, `isClosed_Iic`, `isClosed_frontier`, `mem_closure_iff`, `subset_closure`

The proof also uses 151 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
