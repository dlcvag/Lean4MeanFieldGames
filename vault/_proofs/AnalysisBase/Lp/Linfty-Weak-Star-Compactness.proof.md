---
note: "Linfty-Weak-Star-Compactness"
lean_digest: "sha256:27a6371daf249cfccae42ab5bae6360887ed288ac9fca2907a83c97e58e84b61"
---

<!-- generated:start -->
# Proof of Weak-* compactness in L-infinity

The record of the Lean proof of [[Linfty-Weak-Star-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty`, in `AnalysisBase.Lp.LinftyWeakStar`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `abs_nonneg`, `mul_le_mul_of_nonneg_right`, `one_mul`
- Mathlib.Analysis (7): `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `Real.enorm_eq_ofReal_abs`, `WeakDual.isSeqCompact_closedBall`, `dist_zero_right`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (4): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.one_ne_top`, `ENNReal.toReal_le_of_le_ofReal`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_preimage`
- Mathlib.MeasureTheory (17): `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.aestronglyMeasurable_zero`, `MeasureTheory.eLpNormEssSup_le_of_ae_bound`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`
- Mathlib.Order (7): `Eq.trans_le`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `lt_of_not_ge`, `strictMono_id`
- Mathlib.Topology (3): `Continuous.tendsto`, `Metric.mem_closedBall`, `WeakDual.eval_continuous`

The proof also uses 226 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
