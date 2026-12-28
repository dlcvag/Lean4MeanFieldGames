---
note: "Lipschitz-Domain-Rellich"
lean_digest: "sha256:7481b662f12689d19e9fb4fcf677cfc65669f342b31233c9d09ac158bf1318c2"
---

<!-- generated:start -->
# Proof of Rellich–Kondrachov compactness on a bounded Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Rellich]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.isCompactOperator_valueL_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzExtension`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Sobolev-Restriction-Open-Sets]]

## Theorems used in the proof

- [[Lipschitz-Domain-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Pi.add_apply`, `Pi.smul_apply`, `neg_neg_of_pos`, `one_mul`
- Mathlib.Analysis (2): `IsCompactOperator.clm_comp`, `IsCompactOperator.comp_clm`
- Mathlib.Basic (2): `ENNReal.toReal_mono`, `SetLike.coe_subset_coe`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (13): `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.eLpNorm_mono_measure`
- Mathlib.Order (7): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_of_not_ge`
- Mathlib.Topology (10): `Bornology.IsBounded.subset_ball`, `ContinuousLinearMap.ext`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `closure_mono`, `subset_closure`
- TauCeti.Analysis (4): `TauCeti.W1p.mem_w1p0Submodule_of_isCompact`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.W1p0.isCompactOperator_valueL`, `TauCeti.W1p0.valueL_apply`

The proof also uses 218 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
