---
note: "Simple-Function-Integrability-Equivalence"
lean_digest: "sha256:d585e6025674970430a26a7998d6ae35c07c88a9d2dc8e7d15faafa612afb4eb"
---

<!-- generated:start -->
# Proof of Equivalence of Simple-Function Definitions of Integrability

The record of the Lean proof of [[Simple-Function-Integrability-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integrable_tfae`, in `AnalysisBase.Lp.MeasureComplements`
- `AnalysisBase.Lp.exists_simpleFunc_cauchy_ae_iff_tendstoInMeasure`, in `AnalysisBase.Lp.MeasureComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Completeness-Convergence-In-Measure]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Pi.sub_apply`, `abs_nonneg`, `abs_sub_comm`, `abs_sub_le`, `add_le_add`, `add_zero`, `sub_add_cancel`, `sub_zero`, `zero_le`, `zero_lt_one`
- Mathlib.Analysis (1): `Real.enorm_eq_ofReal_abs`
- Mathlib.Basic (11): `ENNReal.add_lt_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_ofReal`, `ENNReal.zero_div`, `ENNReal.zero_ne_top`
- Mathlib.Data (3): `List.tfae_of_cycle`, `Set.mem_ofPred`, `Set.mem_univ`
- Mathlib.MeasureTheory (28): `AEMeasurable.ae_eq_mk`, `AEMeasurable.measurable_mk`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aemeasurable`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.MemLp.zero`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.measurable`, `MeasureTheory.SimpleFunc.memLp_approxOn`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.SimpleFunc.tendsto_approxOn_Lp_eLpNorm`, `MeasureTheory.TendstoInMeasure.congr_right`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_le_of_tendstoInMeasure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integral_add`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.meas_ge_le_lintegral_div`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_iff`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`
- Mathlib.Order (16): `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.prod_atTop_atTop_eq`, `Filter.tendsto_fst`, `Filter.tendsto_snd`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_rfl`
- Mathlib.Topology (9): `ENNReal.Tendsto.div_const`, `ENNReal.tendsto_ofReal`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.add`, `IsClosed.closure_eq`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_order`

The proof also uses 175 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
