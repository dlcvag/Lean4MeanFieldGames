---
note: "Brownian-Motion-Finite-Dimensional-Laws"
lean_digest: "sha256:e2494658d5fc2d15e0b8755c254cd9626cd3ff3e5f70148d3bb3d2e5bd457569"
---

<!-- generated:start -->
# Proof of The finite-dimensional laws of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Finite-Dimensional-Laws]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.measure_forall_mem_eq_lintegral`, in `AnalysisBase.Stochastic.BrownianMotionTransition`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-Lintegral]]
- [[Transition-Density]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Brownian-Motion-Gaussian]]
- [[Brownian-Motion-Independent-Increments]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Finset.prod_congr`, `Finset.prod_const`, `Finset.prod_mul_distrib`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_neg_distrib`, `abs_of_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `mul_one`, `mul_pos`, `neg_sub`, `pow_one`, `sq_abs`, `sub_nonneg`, `sub_sub_sub_cancel_right`, `zero_le`, `zero_sub`
- Mathlib.Analysis (8): `EuclideanSpace.norm_sq_eq`, `Real.exp_sum`, `Real.pi_pos`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_neg`, `Real.sqrt_eq_rpow`, `WithLp.measurable_toLp`
- Mathlib.Basic (2): `ENNReal.ofReal_prod_of_nonneg`, `Mathlib.Meta.Positivity.nnreal_coe_pos`
- Mathlib.Data (7): `Fin.consEquiv_symm_apply`, `Fin.cons_succ`, `Fin.cons_zero`, `Fin.insertNthEquiv_zero`, `Fintype.card_fin`, `Nat.cast_one`, `Set.ext`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (42): `AEMeasurable.map_map_of_aemeasurable`, `AEMeasurable.of_eval`, `AEMeasurable.sub`, `Finset.measurable_prod`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.const_sub`, `Measurable.div_const`, `Measurable.ennreal_ofReal`, `Measurable.exp`, `Measurable.fun_neg`, `Measurable.norm`, `Measurable.of_eval`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.piFinSuccAbove_apply`, `MeasurableEquiv.piFinSuccAbove_symm_apply`, `MeasurableSet.univ_pi`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_apply_of_aemeasurable`, `MeasureTheory.Measure.map_congr`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.MeasurePreserving.skew_product`, `MeasureTheory.ae_of_all`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_piFinSuccAbove`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.withDensity_apply`, `PiLp.volume_preserving_toLp`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_id'`, `measurable_of_subsingleton_codomain`, `measurable_pi_apply`, `measurable_snd`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `StrictMono.monotone`, `lt_of_le_of_ne'`
- Mathlib.Probability (9): `ProbabilityTheory.HasLaw.congr`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.gaussianPDFReal_pos`, `ProbabilityTheory.gaussianReal_of_var_ne_zero`, `ProbabilityTheory.iIndepFun.comp`, `ProbabilityTheory.iIndepFun.hasLaw_pi`, `ProbabilityTheory.iIndepFun.map_fun_eq_pi_map`, `ProbabilityTheory.measurable_gaussianPDF`
- Mathlib.Topology (3): `Real.dist_eq`, `coe_nndist`, `nndist_eq_zero`
- TauCeti.MeasureTheory (1): `TauCeti.pi_withDensity`

The proof also uses 358 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
