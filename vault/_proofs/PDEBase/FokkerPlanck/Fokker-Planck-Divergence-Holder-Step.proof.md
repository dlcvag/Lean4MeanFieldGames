---
note: "Fokker-Planck-Divergence-Holder-Step"
lean_digest: "sha256:6e5935e3f0e9bc36b431ecc0832384673c87a37ed8757bb0ead9ba33503052a3"
---

<!-- generated:start -->
# Proof of Hölder interpolation step for the Fokker–Planck power iteration

The record of the Lean proof of [[Fokker-Planck-Divergence-Holder-Step]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_divergence_holder_step`, in `PDEBase.FokkerPlanck.DivergenceBound`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Right.add_pos_of_nonneg_of_pos`, `add_pos'`, `div_one`, `div_pos`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_div_div`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `two_pos`
- Mathlib.Analysis (6): `Continuous.rpow_const`, `IsCompact.exists_bound_of_continuousOn`, `Real.rpow_add`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.zero_rpow`
- Mathlib.Basic (2): `Real.holderConjugate_iff`, `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.MeasureTheory (11): `Continuous.aestronglyMeasurable`, `IsCompact.measure_lt_top`, `MeasurableEquiv.measurable`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.measure_mono`, `measurableSet_Ioc`
- Mathlib.Order (10): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (5): `Continuous.continuousOn`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `isCompact_univ_pi`

The proof also uses 282 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
