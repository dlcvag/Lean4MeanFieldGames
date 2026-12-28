---
note: "Lipschitz-Domain-Integration-By-Parts"
lean_digest: "sha256:89a6fba84bd21c1f3c0919b43b79b6e159de3d7f9600b51633388746ce812bd9"
---

<!-- generated:start -->
# Proof of Integration by parts with traces on Lipschitz domains

The record of the Lean proof of [[Lipschitz-Domain-Integration-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.integral_gradient_mul_value_eq`, in `AnalysisBase.Sobolev.LipschitzGreen`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Outward-Normal-Definition]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Sobolev-Restriction-Open-Sets]]

## Theorems used in the proof

- [[Lipschitz-Domain-Extension]]
- [[Lipschitz-Domain-Outward-Normal]]
- [[Lipschitz-Domain-Gauss-Green]]
- [[Lipschitz-Domain-Morrey]]
- [[Lipschitz-Domain-Trace]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Real.ringHom_apply`, `add_apply`, `add_zero`, `mul_assoc`, `mul_comm`, `mul_le_of_le_one_right`, `mul_nonneg`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_apply`, `tsub_zero`, `zero_add`
- Mathlib.Analysis (15): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `Continuous.clm_apply`, `EuclideanSpace.inner_single_right`, `InnerProductSpace.toDual_symm_apply`, `PiLp.norm_apply_le`, `Real.rpow_one`, `TestFunction.contDiff`, `TestFunction.continuous`, `fderiv_fun_mul`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (9): `ENNReal.HolderConjugate.inv_add_inv_eq_one`, `ENNReal.div_top`, `ENNReal.inv_eq_one`, `ENNReal.inv_top`, `ENNReal.natCast_lt_top`, `ENNReal.ofNat_ne_top`, `ENNReal.one_ne_top`, `NNReal.coe_nonneg`, `SetLike.coe_subset_coe`
- Mathlib.Data (4): `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.MeasureTheory (19): `Bornology.IsBounded.measure_lt_top`, `Continuous.measurable`, `ContinuousLinearMap.coeFn_compLp`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousOn.integrableOn_compact`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.of_le`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.isFiniteMeasure_restrict`
- Mathlib.Order (9): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `le_top`, `lt_of_not_ge`
- Mathlib.Topology (19): `Bornology.IsBounded.isCompact_closure`, `Bornology.IsBounded.subset_ball`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `DenseRange.induction_on`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isOpen_ball`, `Real.dist_eq`, `closure_mono`, `continuous_const`, `image_closure_subset_closure_image`, `isClosed_eq`, `subset_closure`
- TauCeti.Analysis (9): `TauCeti.W1p.denseRange_ofTestFunctionₗ_top`, `TauCeti.W1p.gradient_ofExponentLE_ae`, `TauCeti.W1p.gradient_ofTestFunctionₗ`, `TauCeti.W1p.gradient_restrictL_ae`, `TauCeti.W1p.value_ofExponentLE_ae`, `TauCeti.W1p.value_ofTestFunctionₗ`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.gradientTestFunctionLp_apply_ae`, `TauCeti.testFunctionLp_apply_ae`

The proof also uses 339 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
