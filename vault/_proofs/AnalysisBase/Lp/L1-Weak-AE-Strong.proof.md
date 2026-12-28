---
note: "L1-Weak-AE-Strong"
lean_digest: "sha256:0498baab6f63b626e0fe62d94a2fc8ed7bac77062967eb35a1c141b320ebd2f1"
---

<!-- generated:start -->
# Proof of Weak and pointwise convergence give strong convergence in L1

The record of the Lean proof of [[L1-Weak-AE-Strong]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_integral_abs_sub_of_weakL1_of_ae`, in `AnalysisBase.Lp.DunfordPettis`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_one`, `abs_zero`, `div_one`, `div_pos`, `half_pos`, `le_abs_self`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_iff_left₀`, `mul_neg_one`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `sub_mul`, `sub_self`, `sub_zero`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (9): `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `NNReal.enorm_eq`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `WeakDual.isCompact_closedBall`, `dist_zero_right`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (6): `DFunLike.ext`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_ofReal`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_univ_of_forall`, `Set.ext`, `Set.piecewise_eq_of_mem`, `Set.piecewise_eq_of_notMem`
- Mathlib.MeasureTheory (44): `AEMeasurable.abs`, `AEMeasurable.const_mul`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `Measurable.aestronglyMeasurable`, `Measurable.coe_nnreal_real`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.piecewise`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.coeFn_toL1`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.sub`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.ae_eq_rfl`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNormEssSup_le_of_ae_bound`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.exists_pos_lintegral_lt_of_sigmaFinite`, `MeasureTheory.hasFiniteIntegral_iff_enorm`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `aemeasurable_const`, `nullMeasurableSet_lt`
- Mathlib.Order (21): `Eq.trans_le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans`, `Set.mem_iUnion`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `not_lt_of_ge`
- Mathlib.Topology (22): `Continuous.abs`, `Continuous.comp`, `Filter.Tendsto.abs`, `Filter.Tendsto.eventually_lt_const`, `Filter.Tendsto.sub_const`, `IsOpen.mem_nhds`, `Metric.tendsto_atTop`, `Real.dist_eq`, `WeakDual.eval_continuous`, `continuous_const`, `continuous_subtype_val`, `dist_self`, `gt_mem_nhds`, `interior_subset`, `isClosed_iInter`, `isClosed_le`, `isCompact_iff_compactSpace`, `isOpen_induced_iff`, `isOpen_interior`, `nonempty_interior_of_iUnion_of_closed`, `tendsto_const_nhds`, `tendsto_iff_forall_eval_tendsto_topDualPairing`

The proof also uses 425 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
