---
note: "Lipschitz-Domain-Sobolev-Embedding"
lean_digest: "sha256:5ceb0a84872b31a237428c5e06b5f514234824f5f234bc81f2fd04e3fba74bed"
---

<!-- generated:start -->
# Proof of Sobolev inequality on a bounded Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Sobolev-Embedding]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_eLpNorm_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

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

- Mathlib.Algebra (4): `add_eq_zero`, `mul_assoc`, `mul_le_mul'`, `neg_neg_of_pos`
- Mathlib.Analysis (4): `ContinuousLinearMap.le_opENorm`, `enorm_le_iff_norm_le`, `enorm_ne_top`, `finrank_euclideanSpace_fin`
- Mathlib.Basic (5): `ENNReal.coe_ne_top`, `ENNReal.inv_eq_zero`, `ENNReal.inv_top`, `ENNReal.mul_ne_top`, `ENNReal.natCast_ne_top`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (4): `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_mono_measure`
- Mathlib.Order (4): `LE.le.trans`, `le_refl`, `le_top`, `lt_of_not_ge`
- Mathlib.Topology (5): `Bornology.IsBounded.subset_ball`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isOpen_ball`, `closure_mono`
- TauCeti.Analysis (4): `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient`, `TauCeti.W1p.mem_w1p0Submodule_top`, `TauCeti.W1p.norm_gradient_le`, `TauCeti.W1p.value_restrictL_ae`

The proof also uses 224 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
