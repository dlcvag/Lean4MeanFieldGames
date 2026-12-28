---
note: "Periodic-MFG-Unique-Classical"
lean_digest: "sha256:c4471a157a56e856333a8a21bca6bb08b1acdf893f4a4bf96a08dfdc6d8a571a"
---

<!-- generated:start -->
# Proof of Lasry–Lions uniqueness for classical periodic MFG solutions

The record of the Lean proof of [[Periodic-MFG-Unique-Classical]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.periodic_mfg_unique_classical`, in `MFG.Uniqueness.TimeDependent`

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

- [[Bregman-Lasry-Lions-Nonnegativity]]
- [[Periodic-Second-Order-HJB-Unique]]
- [[Periodic-Second-Order-Lasry-Lions-Pairing]]
- [[Periodic-Weak-Fokker-Planck-Of-Classical]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `one_le_two`, `one_ne_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (14): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContinuousLinearEquiv.contDiff`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `PiLp.continuous_toLp`, `contDiff_const`, `contDiff_pi`, `hasFDerivAt_prodMk_right`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (15): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `MeasureTheory.setIntegral_nonneg`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (3): `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`
- Mathlib.Topology (15): `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.prod`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 286 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
