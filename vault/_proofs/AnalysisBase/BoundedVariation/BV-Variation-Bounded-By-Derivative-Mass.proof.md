---
note: "BV-Variation-Bounded-By-Derivative-Mass"
lean_digest: "sha256:2c8fe6f65be2457045329c0c6a41b43118828ebb531253ebb9a65090ec194eb9"
---

<!-- generated:start -->
# Proof of Variation is bounded by derivative mass

The record of the Lean proof of [[BV-Variation-Bounded-By-Derivative-Mass]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_le_gradient_mass`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BV-Derivative]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_neg_distrib`, `Real.ringHom_apply`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `neg_le_abs`, `one_mul`, `sum_apply`
- Mathlib.Analysis (5): `ContDiff.comp`, `ContDiff.continuous`, `ContinuousLinearMap.contDiff`, `PiLp.proj_apply`, `norm_innerSL_le`
- Mathlib.Basic (2): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.toReal_nonneg`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (6): `Continuous.integrable_of_hasCompactSupport`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp`, `MeasureTheory.VectorMeasure.integral_finsetSum_cbm`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.integral_finsetSum`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.ne`, `iSup_le`
- Mathlib.Topology (3): `ContinuousLinearMap.ext`, `HasCompactSupport.comp_left`, `tsupport_comp_subset`

The proof also uses 201 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
