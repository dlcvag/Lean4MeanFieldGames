---
note: "Fokker-Planck-Power-Differential-Inequality"
lean_digest: "sha256:1ec8231f37038d445f2e4b5bfd4de1223667b2dd3e667456c530b33db82d0d6b"
---

<!-- generated:start -->
# Proof of Differential inequality for powers of a Fokker–Planck solution

The record of the Lean proof of [[Fokker-Planck-Power-Differential-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq`, in `PDEBase.FokkerPlanck.PowerIteration`
- `PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq_one_top`, in `PDEBase.FokkerPlanck.PowerIteration`
- `PDEBase.FokkerPlanck.fokker_planck_power_diff_ineq_top_one`, in `PDEBase.FokkerPlanck.PowerIteration`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Fokker-Planck-Power-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `div_one`, `div_pos`, `le_abs_self`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `mul_pow`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `sq`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`
- Mathlib.Analysis (24): `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiffAt.comp`, `ContDiffOn.continuousOn`, `Continuous.inner`, `Continuous.norm`, `Continuous.rpow_const`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `Real.contDiffAt_rpow_const_of_ne`, `Real.hasDerivAt_rpow_const`, `Real.norm_eq_abs`, `Real.rpow_add`, `Real.rpow_pos_of_pos`, `abs_real_inner_le_norm`, `contDiff_iff_contDiffAt`, `norm_smul`, `toReal_enorm`
- Mathlib.Basic (4): `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `Real.holderConjugate_iff`, `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (26): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `IsCompact.measure_lt_top`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.measure_mono`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (13): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `IsCompact.image`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 476 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
