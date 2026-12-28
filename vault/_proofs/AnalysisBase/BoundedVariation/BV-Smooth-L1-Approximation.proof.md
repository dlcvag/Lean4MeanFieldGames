---
note: "BV-Smooth-L1-Approximation"
lean_digest: "sha256:ade5d8a58096c49861d2367de3c9e696cdcbb63677af7dde4ea659093b74ff0a"
---

<!-- generated:start -->
# Proof of Smooth L1 approximation of BV functions

The record of the Lean proof of [[BV-Smooth-L1-Approximation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.smooth_l1_approximation`, in `AnalysisBase.BoundedVariation.VariationDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[BV-Smooth-Variation-Upper-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Right.add_pos_of_nonneg_of_pos`, `div_pos`, `one_div`
- Mathlib.Analysis (7): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.of_le`, `HasCompactSupport.fderiv`, `MeasureTheory.MemLp.exist_eLpNorm_sub_le`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (1): `ENNReal.ofReal_zero`
- Mathlib.Data (2): `Nat.cast_nonneg'`, `Nat.cast_one`
- Mathlib.MeasureTheory (6): `Continuous.integrable_of_hasCompactSupport`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.hasFiniteIntegral_iff_norm`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (3): `LE.le.trans_lt`, `bot_le`, `le_rfl`
- Mathlib.Topology (3): `ENNReal.tendsto_ofReal`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 167 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
