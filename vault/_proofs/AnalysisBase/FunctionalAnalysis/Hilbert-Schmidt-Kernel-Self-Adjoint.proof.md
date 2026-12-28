---
note: "Hilbert-Schmidt-Kernel-Self-Adjoint"
lean_digest: "sha256:0ade8b852e68d55d146a4224a55821a1fbca88303c15fbf74e910d8f885d6c51"
---

<!-- generated:start -->
# Proof of Self-Adjointness Criterion for Hilbert-Schmidt Integral Operators

The record of the Lean proof of [[Hilbert-Schmidt-Kernel-Self-Adjoint]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator_isSelfAdjoint_iff`, in `AnalysisBase.FunctionalAnalysis.HilbertSchmidtKernel`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Hilbert-Schmidt-Integral-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Hilbert-Schmidt-Kernel-Conjugate-Transpose]]
- [[Hilbert-Schmidt-Kernel-Sections-Integrable]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `IsSelfAdjoint.eq_1`, `Pi.sub_apply`, `RingHomCompTriple.comp_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `map_mul`, `map_one`, `map_zero`, `mul_comm`, `mul_one`, `mul_pow`, `one_mul`, `sub_eq_zero`, `sub_mul`, `sub_self`, `zero_add`
- Mathlib.Analysis (7): `ContinuousLinearMap.eq_adjoint_iff`, `ContinuousLinearMap.star_eq_adjoint`, `RCLike.continuous_conj`, `RCLike.inner_apply`, `RCLike.norm_conj`, `inner_zero_right`, `norm_mul`
- Mathlib.Basic (2): `ENNReal.mul_ne_top`, `Fact.elim`
- Mathlib.Data (7): `Set.ext`, `Set.inter_subset_right`, `Set.mem_ofPred`, `Set.mem_prod`, `Set.mem_univ`, `Set.prod_inter_prod`, `Set.univ_inter`
- Mathlib.MeasureTheory (52): `Continuous.comp_aestronglyMeasurable`, `Filter.EventuallyEq.restrict`, `MeasurableSet.inter`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.AEStronglyMeasurable.comp_fst`, `MeasureTheory.AEStronglyMeasurable.comp_snd`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.IntegrableOn.congr_fun_ae`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.ext_iff`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.iUnion_spanningSets`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.integrableOn_Lp_of_measure_ne_top`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_iUnion`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.measurableSet_spanningSets`, `MeasureTheory.measure_iUnion_null_iff`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_spanningSets_lt_top`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `generateFrom_prod`, `integral_conj`, `isPiSystem_prod`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_lt`, `LT.lt.ne`, `Set.mem_iUnion`
- Mathlib.Topology (2): `ContinuousLinearMap.ext`, `tsum_zero`

The proof also uses 201 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
