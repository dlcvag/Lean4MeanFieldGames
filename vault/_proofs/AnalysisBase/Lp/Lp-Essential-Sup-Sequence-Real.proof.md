---
note: "Lp-Essential-Sup-Sequence-Real"
lean_digest: "sha256:6c58441799194eb8f18350061e3b1ed7da51663ae0888c189617fa219ceb8a21"
---

<!-- generated:start -->
# Proof of A sequence realizing the essential supremum of a bounded family

The record of the Lean proof of [[Lp-Essential-Sup-Sequence-Real]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_seq_runningMax_tendsto_ae_upper`, in `AnalysisBase.Lp.EssentialSupSequence`
- `AnalysisBase.Lp.exists_mem_ae_dominating`, in `AnalysisBase.Lp.EssentialSupSequence`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `div_pos`, `exists_nat_one_div_lt`, `mul_comm`, `neg_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `zero_add`
- Mathlib.Analysis (6): `Real.arctan_injective`, `Real.arctan_lt_pi_div_two`, `Real.arctan_strictMono`, `Real.continuous_arctan`, `Real.neg_pi_div_two_lt_arctan`, `Real.norm_eq_abs`
- Mathlib.Data (23): `Finset.coe_singleton`, `Finset.countable_toSet`, `Finset.exists_nat_subset_range`, `Finset.insert_nonempty`, `Finset.le_sup'`, `Finset.mem_attach`, `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_range`, `Finset.nonempty_range_add_one`, `Finset.singleton_nonempty`, `Finset.sup'.congr_simp`, `Finset.sup'_apply`, `Finset.sup'_congr`, `Finset.sup'_induction`, `Finset.sup'_insert`, `Finset.sup'_le`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.exists_eq_range`, `Set.countable_iUnion`, `Set.iUnion_subset`
- Mathlib.MeasureTheory (15): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.sup`, `Continuous.measurable`, `Measurable.comp_aemeasurable`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `aemeasurable_of_tendsto_metrizable_ae'`
- Mathlib.Order (24): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.mem_iUnion`, `StrictMono.monotone`, `exists_lt_of_lt_csSup`, `le_antisymm`, `le_csSup`, `le_max_left`, `le_max_right`, `le_rfl`, `le_sup_left`, `le_sup_right`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_assoc`, `max_le`, `max_le_max`, `sup_comm`
- Mathlib.Topology (7): `Continuous.tendsto`, `Filter.Tendsto.max`, `le_of_tendsto'`, `tendsto_atTop_ciSup`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_order`

The proof also uses 303 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
