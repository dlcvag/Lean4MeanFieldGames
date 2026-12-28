---
note: "Lipschitz-Domain-Trace-Composition-Top"
lean_digest: "sha256:ae939f4655cb8f8f18a776e5cd8ae5bb28180c49846a0d770a0938d9b268da15"
---

<!-- generated:start -->
# Proof of The trace of a Lipschitz function of a Sobolev function at $p=\infty$

The record of the Lean proof of [[Lipschitz-Domain-Trace-Composition-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.IsBoundaryTrace.comp_ae_eq_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`
- `AnalysisBase.Sobolev.IsBoundaryTrace.posPart_sub_ae_eq_top`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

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

- Mathlib.Algebra (4): `abs_max_sub_max_le_abs`, `mul_nonneg`, `one_mul`, `tsub_zero`
- Mathlib.Analysis (2): `Real.rpow_one`, `norm_nonneg`
- Mathlib.Basic (3): `ENNReal.div_top`, `ENNReal.natCast_lt_top`, `NNReal.coe_nonneg`
- Mathlib.Data (2): `Nat.cast_add`, `Nat.cast_one`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_eq`
- Mathlib.Topology (5): `Continuous.comp`, `Continuous.continuousOn`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`

The proof also uses 186 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
