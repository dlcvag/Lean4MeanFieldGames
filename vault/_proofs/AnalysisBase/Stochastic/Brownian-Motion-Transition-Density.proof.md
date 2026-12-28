---
note: "Brownian-Motion-Transition-Density"
lean_digest: "sha256:8e72f936046ae8f7c11a2ac61d87a11aebdf1e948bf8adc521f06f7f603f8cd6"
---

<!-- generated:start -->
# Proof of The transition density and the law of Brownian motion at a fixed time

The record of the Lean proof of [[Brownian-Motion-Transition-Density]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.lintegral_transitionDensity`, in `AnalysisBase.Stochastic.BrownianMotionTransition`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.map_eval_eq_withDensity`, in `AnalysisBase.Stochastic.BrownianMotionTransition`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-Lintegral]]
- [[Transition-Density]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Finset.prod_congr`, `Finset.prod_const`, `Finset.prod_mul_distrib`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_neg_distrib`, `add_zero`, `mul_one`, `mul_pos`, `pow_one`, `sq_abs`, `sub_add_cancel`, `zero_add`, `zero_le`
- Mathlib.Analysis (8): `EuclideanSpace.norm_sq_eq`, `Real.exp_sum`, `Real.pi_pos`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_neg`, `Real.sqrt_eq_rpow`, `WithLp.measurable_toLp`
- Mathlib.Basic (2): `ENNReal.ofReal_prod_of_nonneg`, `Mathlib.Meta.Positivity.nnreal_coe_pos`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (13): `AEMeasurable.map_map_of_aemeasurable`, `Measurable.aemeasurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.univ`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.ae_of_all`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.withDensity_apply`, `PiLp.volume_preserving_toLp`, `measurable_pi_apply`
- Mathlib.Order (4): `LT.lt.le`, `LT.lt.ne'`, `lt_of_le_of_ne'`, `ne_of_gt`
- Mathlib.Probability (9): `ProbabilityTheory.HasLaw.comp`, `ProbabilityTheory.HasLaw.congr`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_eval`, `ProbabilityTheory.gaussianPDFReal_pos`, `ProbabilityTheory.gaussianReal_map_add_const`, `ProbabilityTheory.gaussianReal_of_var_ne_zero`, `ProbabilityTheory.iIndepFun.comp`, `ProbabilityTheory.iIndepFun.hasLaw_pi`, `ProbabilityTheory.measurable_gaussianPDF`
- TauCeti.MeasureTheory (1): `TauCeti.pi_withDensity`

The proof also uses 278 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
