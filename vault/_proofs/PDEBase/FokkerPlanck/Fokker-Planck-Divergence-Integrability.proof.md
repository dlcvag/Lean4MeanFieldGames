---
note: "Fokker-Planck-Divergence-Integrability"
lean_digest: "sha256:23fd4f3d176048032e48c008815f402510c37562e974c2728ac8cef6c706c202"
---

<!-- generated:start -->
# Proof of Integrability of Fokker–Planck solutions from a bound on the divergence of the drift

The record of the Lean proof of [[Fokker-Planck-Divergence-Integrability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_divergence_bound`, in `PDEBase.FokkerPlanck.DivergenceBound`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Fokker-Planck-Divergence-Bound-Step]]
- [[Fokker-Planck-Mass-Conservation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `add_comm`, `div_lt_one`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `mul_div_cancel₀`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_div_div`, `one_lt_div`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_one₀`, `pow_pos`, `pow_succ`, `pow_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `two_pos`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (11): `ContDiff.continuous`, `Continuous.rpow_const`, `IsCompact.exists_bound_of_continuousOn`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `UnitAddTorus.integral_preimage`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Basic (2): `Real.holderConjugate_iff`, `forall_true_left`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (24): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `IsCompact.measure_lt_top`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.measure_mono`, `MeasureTheory.probReal_univ`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (15): `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `Ioi_mem_nhds`, `IsCompact.image`, `continuous_const`, `isCompact_univ_pi`, `tendsto_const_nhds`

The proof also uses 379 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
