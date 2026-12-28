---
note: "Optimal-Coupling-Realization-On-Rich-Space"
lean_digest: "sha256:0cfda3bb7d024db4b4d50b8e32dfafe54867728404b9169446714487dc4868fd"
---

<!-- generated:start -->
# Proof of Optimal couplings are realized by random variables on a rich probability space

The record of the Lean proof of [[Optimal-Coupling-Realization-On-Rich-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist`, in `AnalysisBase.Transport.RichSpace`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Law-Of-L2-Random-Variable]]
- [[Mathlib-Integral]]
- [[Rich-Probability-Space]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Law-Realization-On-Rich-Space]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Even.pow_nonneg`, `even_two_mul`, `sub_zero`, `two_ne_zero`
- Mathlib.Analysis (7): `Continuous.norm`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_two`, `edist_eq_enorm_sub`
- Mathlib.Basic (3): `ENNReal.ofNat_ne_top`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_ofReal`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.MeasureTheory (17): `Continuous.aestronglyMeasurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasureTheory.Measure.map_map`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.ProbabilityMeasure.toMeasure_injective`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_enorm`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_map`, `MeasureTheory.integral_nonneg`, `MeasureTheory.memLp_congr_enorm`, `measurable_edist`, `measurable_edist_left`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `lt_top_iff_ne_top`
- Mathlib.Topology (4): `Continuous.pow`, `Continuous.sub`, `continuous_fst`, `continuous_snd`
- TauCeti.MeasureTheory (11): `TauCeti.IsCoupling.isProbabilityMeasure`, `TauCeti.IsCoupling.measurePreserving_fst`, `TauCeti.IsCoupling.measurePreserving_snd`, `TauCeti.WassersteinSpace.dist_def`, `TauCeti.WassersteinSpace.ext`, `TauCeti.WassersteinSpace.hasFiniteMoment`, `TauCeti.WassersteinSpace.wassersteinEDist_ne_top`, `TauCeti.exists_coe_eq_map_of_memLp`, `TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist`, `TauCeti.hasFiniteMoment_map_iff_memLp_edist`, `TauCeti.isCoupling_prod`

The proof also uses 166 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
