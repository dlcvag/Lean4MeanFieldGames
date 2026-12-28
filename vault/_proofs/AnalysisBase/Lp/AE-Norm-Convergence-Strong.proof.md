---
note: "AE-Norm-Convergence-Strong"
lean_digest: "sha256:17a59835ac42b63069ccb52a37c68e9a96658b1cb03d8577b7fef9437edbd197"
---

<!-- generated:start -->
# Proof of Almost-everywhere convergence with convergence of norms is strong convergence

The record of the Lean proof of [[AE-Norm-Convergence-Strong]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto`, in `AnalysisBase.Lp.AeLimits`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Brezis-Lieb]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `abs_nonneg`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `sub_self`, `zero_lt_one`
- Mathlib.Analysis (6): `Bornology.IsBounded.exists_norm_le`, `Filter.Tendsto.rpow_const`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.zero_rpow`
- Mathlib.Basic (7): `ENNReal.abs_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofReal`
- Mathlib.Data (1): `Set.mem_range_self`
- Mathlib.MeasureTheory (6): `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`
- Mathlib.Order (6): `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`
- Mathlib.Topology (4): `ENNReal.tendsto_ofReal`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.sub`, `Metric.isBounded_range_of_tendsto`

The proof also uses 142 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
