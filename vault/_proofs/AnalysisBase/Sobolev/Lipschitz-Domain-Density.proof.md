---
note: "Lipschitz-Domain-Density"
lean_digest: "sha256:cd5f0dc7d66f2f40d1ef0d9038f398590699bf75b976cd094ad51e31ea6b7f76"
---

<!-- generated:start -->
# Proof of Density of functions smooth up to the boundary on a Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Density]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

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
- [[Sobolev-Restriction-Open-Sets]]

## Theorems used in the proof

- [[Lipschitz-Domain-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `neg_neg_of_pos`
- Mathlib.Analysis (2): `TestFunction.contDiff`, `TestFunction.hasCompactSupport`
- Mathlib.Basic (1): `SetLike.coe_subset_coe`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`
- Mathlib.Order (5): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_top`, `lt_of_not_ge`
- Mathlib.Topology (6): `Bornology.IsBounded.subset_ball`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isOpen_ball`, `closure_mono`, `image_closure_subset_closure_image`
- TauCeti.Analysis (4): `TauCeti.W1p.denseRange_ofTestFunctionₗ_top`, `TauCeti.W1p.value_ofTestFunctionₗ`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.testFunctionLp_apply_ae`

The proof also uses 196 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
