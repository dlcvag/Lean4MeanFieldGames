---
note: "L2-Law-Wasserstein-Stability"
lean_digest: "sha256:fa24a14487f5d5103be18445ad5c6e8d7a6d7419fb08f4b1dce5fc3c6d2e970f"
---

<!-- generated:start -->
# Proof of Stability of laws of square-integrable random variables in the Wasserstein space

The record of the Lean proof of [[L2-Law-Wasserstein-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Transport.lawOfFun_congr_ae`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.dist_lawOfFun_sq_le`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.dist_lawOfLp_le`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.dist_pairLaw_sq_le`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.dist_safeLaw_sq_le`, in `AnalysisBase.Transport.LawOfL2`
- `AnalysisBase.Transport.dist_safePairLaw_sq_le`, in `AnalysisBase.Transport.LawOfL2`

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

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Even.pow_nonneg`, `even_two_mul`, `pow_le_pow_left₀`, `two_ne_zero`
- Mathlib.Analysis (7): `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_two`, `WithLp.prod_norm_sq_eq_of_L2`, `edist_eq_enorm_sub`
- Mathlib.Basic (4): `ENNReal.ofNat_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_ofReal`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (26): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.prodMk`, `Measurable.aemeasurable`, `Measurable.comp_aemeasurable`, `Measurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.map_congr`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ProbabilityMeasure.toMeasure_injective`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_enorm`, `MeasureTheory.eLpNorm_map_measure`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_nonneg`, `measurable_edist`, `measurable_id`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `LE.le.trans_eq`
- Mathlib.Topology (1): `dist_nonneg`
- TauCeti.MeasureTheory (7): `MeasureTheory.Measure.isCoupling_diagonalCoupling`, `TauCeti.IsCoupling.measurePreserving_fst`, `TauCeti.IsCoupling.measurePreserving_snd`, `TauCeti.WassersteinSpace.dist_def`, `TauCeti.WassersteinSpace.ext`, `TauCeti.exists_coe_eq_map_of_memLp`, `TauCeti.wassersteinEDist_map_le_eLpNorm`

The proof also uses 192 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
