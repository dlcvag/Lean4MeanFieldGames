---
note: "Law-Realization-On-Rich-Space"
lean_digest: "sha256:9706936e55284c23045724f298029064c91959786d6210138a677135ac42b66a"
---

<!-- generated:start -->
# Proof of Every law of the Wasserstein space is realized on a rich probability space

The record of the Lean proof of [[Law-Realization-On-Rich-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Transport.IsRichSpace.exists_measurable_map_eq`, in `AnalysisBase.Transport.RichSpace`
- `AnalysisBase.Transport.exists_memLp_lawOfFun_eq`, in `AnalysisBase.Transport.RichSpace`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Law-Of-L2-Random-Variable]]
- [[Rich-Probability-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `sub_zero`, `zero_le_one`
- Mathlib.Analysis (1): `edist_eq_enorm_sub`
- Mathlib.Data (1): `Set.ext`
- Mathlib.MeasureTheory (15): `Continuous.measurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasureTheory.Measure.Subtype.volume_def`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ProbabilityMeasure.toMeasure_injective`, `MeasureTheory.memLp_congr_enorm`, `MeasureTheory.nonempty_of_isProbabilityMeasure`, `comap_subtype_coe_apply`, `measurableSet_Icc`, `measurable_edist_left`
- Mathlib.Order (3): `Filter.Eventually.of_forall`, `Set.projIcc_of_mem`, `Set.projIcc_val`
- Mathlib.Probability (1): `MeasureTheory.Measure.exists_measurable_map_eq`
- Mathlib.Topology (1): `continuous_projIcc`
- TauCeti.MeasureTheory (4): `TauCeti.WassersteinSpace.ext`, `TauCeti.WassersteinSpace.hasFiniteMoment`, `TauCeti.exists_coe_eq_map_of_memLp`, `TauCeti.hasFiniteMoment_map_iff_memLp_edist`

The proof also uses 103 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
