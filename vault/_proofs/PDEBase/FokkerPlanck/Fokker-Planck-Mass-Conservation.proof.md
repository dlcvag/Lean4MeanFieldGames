---
note: "Fokker-Planck-Mass-Conservation"
lean_digest: "sha256:e80b3fab28758f29da862e503e047658c292ea068de5170e5a64125d4ace2039"
---

<!-- generated:start -->
# Proof of Conservation of mass for the Fokker–Planck equation on the torus

The record of the Lean proof of [[Fokker-Planck-Mass-Conservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_mass_conservation`, in `PDEBase.FokkerPlanck.ClassicalBasics`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Torus-C1-Integral-Partial-Derivative-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Finset.sum_congr`, `Finset.sum_eq_zero`, `eq_sub_of_add_eq`, `sub_eq_zero`, `sub_self`
- Mathlib.Analysis (30): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.prodMk`, `ContDiffOn.comp`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `UniqueDiffOn.prod`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `hasDerivAt_const`, `hasDerivAt_id`, `uniqueDiffOn_Icc`, `uniqueDiffOn_univ`
- Mathlib.Data (1): `Set.ext`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (18): `Continuous.locallyIntegrable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `eq_or_lt_of_le`, `le_rfl`
- Mathlib.Topology (14): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 235 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
