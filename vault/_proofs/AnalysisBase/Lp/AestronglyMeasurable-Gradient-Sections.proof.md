---
note: "AestronglyMeasurable-Gradient-Sections"
lean_digest: "sha256:3984b4b814f7056e7f52b7543eb0aebbd4a3e7ec2a11b179eead02d8dd8f95a5"
---

<!-- generated:start -->
# Proof of Measurable momentum-gradient sections

The record of the Lean proof of [[AestronglyMeasurable-Gradient-Sections]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.aestronglyMeasurable_gradient_sections`, in `AnalysisBase.Lp.CaratheodoryComposition`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Has-Gradient-At]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_pos`, `one_mul`, `one_smul`, `zero_add`, `zero_smul`
- Mathlib.Analysis (10): `EuclideanSpace.inner_single_right`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasGradientAt.hasFDerivAt`, `PiLp.continuous_toLp`, `hasDerivAt_id`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (2): `Nat.cast_nonneg'`, `Nat.cast_one`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (7): `AEMeasurable.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.const_mul`, `MeasureTheory.AEStronglyMeasurable.sub`, `aemeasurable_pi_iff`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (1): `tendsto_nhdsWithin_iff`

The proof also uses 241 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
