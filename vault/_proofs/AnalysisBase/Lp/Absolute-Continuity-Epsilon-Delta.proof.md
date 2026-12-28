---
note: "Absolute-Continuity-Epsilon-Delta"
lean_digest: "sha256:bd16c9378eb726c06358158835577d676881726027f85018d56441ed3fe08ef6"
---

<!-- generated:start -->
# Proof of Epsilon-Delta Characterization of Absolute Continuity

The record of the Lean proof of [[Absolute-Continuity-Epsilon-Delta]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_delta_of_absolutelyContinuous`, in `AnalysisBase.Lp.MeasureComplements`
- `AnalysisBase.Lp.exists_delta_totalVariation_of_absolutelyContinuous`, in `AnalysisBase.Lp.MeasureComplements`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Pi.one_apply`, `Set.indicator_le_indicator_of_subset`, `Set.indicator_le_self'`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `div_pos`, `inv_inv`, `one_div`, `pow_pos`, `zero_le`, `zero_lt_two`
- Mathlib.Analysis (1): `ENNReal.tsum_geometric`
- Mathlib.Basic (7): `ENNReal.ofNat_lt_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.one_sub_inv_two`
- Mathlib.Data (2): `Nat.cast_one`, `Set.subset_iUnion`
- Mathlib.MeasureTheory (14): `Measurable.indicator`, `MeasurableSet.iInter`, `MeasurableSet.iUnion`, `MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable`, `MeasureTheory.SignedMeasure.absolutelyContinuous_ennreal_iff`, `MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk`, `MeasureTheory.VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure`, `MeasureTheory.limsup_lintegral_le`, `MeasureTheory.lintegral_indicator_one`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_limsup_atTop_eq_zero`, `MeasureTheory.measure_lt_top`, `measurable_const`
- Mathlib.Order (21): `Filter.Eventually.frequently`, `Filter.Eventually.of_forall`, `Filter.isBounded_le_of_top`, `Filter.isCobounded_le_of_bot`, `Filter.le_limsup_of_frequently_le`, `Filter.limsup_congr`, `Filter.limsup_const`, `Filter.limsup_eq_iInf_iSup_of_nat`, `Filter.limsup_le_of_le`, `Filter.mem_limsup_iff_frequently_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `le_of_lt`, `le_refl`, `lt_top_iff_ne_top`, `ne_top_of_le_ne_top`, `not_lt_of_ge`
- Mathlib.Topology (1): `ENNReal.tsum_le_tsum`

The proof also uses 144 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
