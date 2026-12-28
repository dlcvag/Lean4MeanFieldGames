---
note: "Morrey-Inequality-Whole-Space"
lean_digest: "sha256:63d8d5462098514ed11dcab12aaae0f5716a8b6ed1e2115729824cb71579278f"
---

<!-- generated:start -->
# Proof of Morrey's theorem on $W^{1,p}(\mathbb R^N)$ for $p>N$

The record of the Lean proof of [[Morrey-Inequality-Whole-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.w1p_holderWith_ae_eq_value_wholeSpace`, in `AnalysisBase.Sobolev.BrezisCrosswalk`
- `AnalysisBase.Sobolev.w1p_exists_bound_ae_eq_value_wholeSpace`, in `AnalysisBase.Sobolev.BrezisCrosswalk`
- `AnalysisBase.Sobolev.w1p_exists_lipschitz_ae_eq_value_wholeSpace`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `tsub_zero`
- Mathlib.Analysis (3): `ContinuousLinearMap.le_opNorm`, `Real.norm_eq_abs`, `Real.rpow_one`
- Mathlib.Basic (2): `ENNReal.div_top`, `ENNReal.toReal_mono`
- Mathlib.Data (1): `Set.subset_univ`
- Mathlib.MeasureTheory (6): `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.ae.congr_simp`, `MeasureTheory.eLpNorm_mono_measure`
- Mathlib.Order (3): `LE.le.trans`, `le_of_lt`, `le_rfl`
- Mathlib.Topology (3): `BoundedContinuousFunction.norm_coe_le_norm`, `Real.dist_eq`, `dist_nonneg`
- TauCeti.Analysis (6): `TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le`, `TauCeti.HolderSpace.toBoundedContinuousFunction_apply`, `TauCeti.W1p.ae_eq_preciseRepresentative`, `TauCeti.W1p.exists_dist_preciseRepresentative_le`, `TauCeti.W1p.exists_holderWith_ae_eq_value`, `TauCeti.W1p.value_ae_eq_morreyEmbedding`

The proof also uses 157 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
