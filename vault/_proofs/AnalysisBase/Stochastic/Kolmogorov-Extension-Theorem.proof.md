---
note: "Kolmogorov-Extension-Theorem"
lean_digest: "sha256:a5d719fd38cd95bff8ccff2844daf8ec3c90b7476f364551446fd37d12f57970"
---

<!-- generated:start -->
# Proof of Kolmogorov's extension theorem

The record of the Lean proof of [[Kolmogorov-Extension-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_isProjectiveLimit`, in `AnalysisBase.Stochastic.ProjectiveLimit`
- `AnalysisBase.Stochastic.exists_process_of_consistent`, in `AnalysisBase.Stochastic.KolmogorovExtension`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_comm`
- Mathlib.Data (28): `Fin.append_injective_iff`, `Fin.append_left`, `Fin.append_right`, `Fin.castAdd_injective`, `Fin.forall_fin_add`, `Finset.card_sdiff_add_card_eq_card`, `Finset.countable_toSet`, `Finset.map_subset_map`, `Finset.mem_image`, `Finset.mem_image_of_mem`, `Finset.mem_map_of_mem`, `Finset.mem_sdiff`, `Finset.mem_singleton_self`, `Finset.mem_subtype`, `Finset.mem_univ`, `Fintype.bijective_iff_injective_and_card`, `Fintype.card_coe`, `Fintype.card_congr`, `Fintype.card_fin`, `Set.Countable.to_subtype`, `Set.countable_iUnion`, `Set.eq_empty_iff_forall_notMem`, `Set.ext`, `Set.mem_preimage`, `Set.mem_univ`, `Set.mem_univ_pi`, `Set.pi_univ`, `Subtype.val_injective`
- Mathlib.Logic (6): `Equiv.apply_symm_apply`, `Equiv.injective`, `Equiv.ofBijective.congr_simp`, `Equiv.ofBijective_apply`, `Equiv.symm_apply_apply`, `Equiv.symm_apply_eq`
- Mathlib.MeasureTheory (33): `Finset.measurable_restrict`, `Finset.measurable_restrict₂`, `Measurable.of_eval`, `MeasurableSet.cylinder`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ`, `MeasurableSet.univ_pi`, `MeasureTheory.AddContent.measure_eq`, `MeasureTheory.IsProjectiveLimit.isProbabilityMeasure`, `MeasureTheory.IsProjectiveLimit.measure_cylinder`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_map`, `MeasureTheory.addContent_iUnion_eq_sum_of_tendsto_zero`, `MeasureTheory.cylinder.eq_1`, `MeasureTheory.cylinder_mem_measurableCylinders`, `MeasureTheory.ext_of_generate_finite`, `MeasureTheory.generateFrom_measurableCylinders`, `MeasureTheory.isSetRing_measurableCylinders`, `MeasureTheory.isSetSemiring_measurableCylinders`, `MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_ne_top`, `MeasureTheory.mem_cylinder`, `MeasureTheory.mem_measurableCylinders`, `MeasureTheory.nonempty_of_isProbabilityMeasure`, `MeasureTheory.projectiveFamilyContent_congr`, `MeasureTheory.projectiveFamilyContent_cylinder`, `MeasureTheory.projectiveFamilyContent_ne_top`, `MeasureTheory.tendsto_measure_iInter_atTop`, `generateFrom_pi`, `isPiSystem_pi`, `measurable_pi_apply`
- Mathlib.Order (5): `Eq.ge`, `Eq.le`, `Filter.tendsto_congr`, `Set.mem_iInter`, `Set.mem_iUnion`
- TauCeti.MeasureTheory (1): `TauCeti.Measure.exists_isProjectiveLimit_of_countable`

The proof also uses 164 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
