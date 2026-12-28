---
note: "Periodic-Second-Order-Lasry-Lions-Pairing"
lean_digest: "sha256:ee41c708e226eaa7ad8c812c97637421305e3f18557e07ad7f3b94da5dc72677"
---

<!-- generated:start -->
# Proof of Second-order spacetime Lasry–Lions pairing on the periodic cylinder

The record of the Lean proof of [[Periodic-Second-Order-Lasry-Lions-Pairing]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.periodic_secondOrder_lasryLions_pairing`, in `MFG.Uniqueness.TimeDependent`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Euclidean-Spatial-Gradient]]
- [[Euclidean-Spatial-Laplacian]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_sub_distrib`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `one_le_two`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_sub`
- Mathlib.Analysis (26): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sub`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.deriv`, `HasDerivAt.fun_sub`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `PiLp.continuous_toLp`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_prodMk_right`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (17): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (2): `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`
- Mathlib.Topology (15): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.sub_apply`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 301 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
