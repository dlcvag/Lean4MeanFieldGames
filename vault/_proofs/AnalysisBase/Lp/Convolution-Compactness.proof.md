---
note: "Convolution-Compactness"
lean_digest: "sha256:d16e5f2286a0fb451b896be3c7faf1634ab0e5857843d1661408b0b2fcd91a33"
---

<!-- generated:start -->
# Proof of Compactness of Convolution with an $L^1$ Kernel

The record of the Lean proof of [[Convolution-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.convolution_compactness`, in `AnalysisBase.Lp.KolmogorovRieszCorollaries`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convolution-Exists-At]]
- [[Uniform-Lp-Tails]]

## Theorems used in the proof

- [[Kolmogorov-Riesz]]
- [[Kolmogorov-Riesz-Local]]
- [[Young-Convolution-Euclidean]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `div_mul_cancel₀`, `div_pos`, `inv_one`, `mul_le_mul'`, `mul_nonneg`, `neg_zero`, `one_pos`, `zero_add`
- Mathlib.Analysis (1): `isBounded_iff_forall_norm_le`
- Mathlib.Basic (11): `ENNReal.mul_lt_mul_iff_left`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `Set.toFinite`
- Mathlib.MeasureTheory (11): `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.sub`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_refl`, `le_rfl`, `lt_of_lt_of_le`
- Mathlib.Topology (1): `Set.Finite.totallyBounded`

The proof also uses 210 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
