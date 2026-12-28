---
note: "Brownian-Motion-Continuous-Version"
lean_digest: "sha256:e13dabd371ba84961f2600634491fb1ac12562df02c3e2d5bac00405e39ced96"
---

<!-- generated:start -->
# Proof of Brownian motion has a continuous version

The record of the Lean proof of [[Brownian-Motion-Continuous-Version]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.exists_continuous_version`, in `AnalysisBase.Stochastic.KolmogorovContinuity`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Brownian-Motion-Fourth-Moment]]
- [[Kolmogorov-Continuity-Theorem]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `neg_neg_of_pos`
- Mathlib.Analysis (3): `ENNReal.ofReal_rpow_of_nonneg`, `Real.rpow_nonneg`, `edist_eq_enorm_sub`
- Mathlib.Basic (5): `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (10): `Continuous.measurable`, `Finset.measurable_restrict`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.of_eval`, `MeasurableEquiv.measurable`, `MeasureTheory.IsProjectiveLimit.unique`, `MeasureTheory.Measure.map_congr`, `MeasureTheory.Measure.map_map`, `MeasureTheory.ae_all_iff`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_of_lt`, `le_of_not_gt`
- Mathlib.Probability (2): `ProbabilityTheory.IsPreBrownianReal.congr`, `ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map`
- Mathlib.Topology (2): `NNReal.dist_eq`, `edist_dist`

The proof also uses 207 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
