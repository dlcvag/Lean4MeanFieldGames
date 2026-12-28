---
note: "Brownian-Motion-Fourth-Moment"
lean_digest: "sha256:af4e5ed274190aca2b29683e1d81b7e562b9da14cbc6ec920862abc12233130a"
---

<!-- generated:start -->
# Proof of The fourth moment of the increments of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Fourth-Moment]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_norm_sub_pow_four`, in `AnalysisBase.Stochastic.BrownianMotionFourthMoment`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_pow_four`, in `AnalysisBase.Stochastic.BrownianMotionFourthMoment`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.isKolmogorovProcess`, in `AnalysisBase.Stochastic.BrownianMotionFourthMoment`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Brownian-Motion-Mean]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Even.pow_nonneg`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_ite_eq`, `Finset.sum_mul_sum`, `Polynomial.aeval_X`, `Polynomial.derivative_X`, `abs_nonneg`, `add_zero`, `even_two_mul`, `map_mul`, `map_one`, `map_sub`, `mul_one`, `mul_pow`, `neg_eq_zero`, `nsmul_eq_mul`, `pow_mul`, `smul_add`, `sq`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (6): `ENNReal.rpow_ofNat`, `EuclideanSpace.real_norm_sq_eq`, `Real.sq_sqrt`, `dist_eq_norm`, `norm_nonneg`, `norm_pow`
- Mathlib.Basic (7): `ENNReal.natCast_ne_top`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_pow`, `NNReal.coe_nonneg`, `NNReal.eq`, `NNReal.mk.congr_simp`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (28): `Continuous.aestronglyMeasurable`, `Measurable.aemeasurable`, `Measurable.pow_const`, `Measurable.sub`, `MeasureTheory.AEStronglyMeasurable.fun_pow`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.sub`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_norm_pow'`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integrable_norm_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_map`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.probReal_univ`, `aemeasurable_id`, `aestronglyMeasurable_id`, `measurable_pi_apply`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `le_of_eq`
- Mathlib.Probability (12): `ProbabilityTheory.HasLaw.integral_comp`, `ProbabilityTheory.HasLaw.memLp_comp`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.gaussianReal_map_const_mul`, `ProbabilityTheory.iIndepFun.indepFun`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.memLp_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.RingTheory (2): `Polynomial.hermite_one`, `Polynomial.hermite_succ`
- Mathlib.Topology (6): `Continuous.fun_pow`, `NNReal.dist_eq`, `Real.dist_eq`, `coe_nndist`, `continuous_id'`, `edist_dist`
- TauCeti.Analysis (1): `TauCeti.integral_hermite_mul_hermite_gaussianReal`

The proof also uses 299 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
