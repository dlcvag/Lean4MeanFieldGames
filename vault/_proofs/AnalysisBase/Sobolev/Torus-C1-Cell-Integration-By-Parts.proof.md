---
note: "Torus-C1-Cell-Integration-By-Parts"
lean_digest: "sha256:c7e565ecafc567b7b22129b69dff96b508663657520fbd7ad6a056ccb3508f4a"
---

<!-- generated:start -->
# Proof of Integration by parts over the periodic cell

The record of the Lean proof of [[Torus-C1-Cell-Integration-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderGreen.periodic_cell_integration_by_parts_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Torus-C1-Integral-Partial-Derivative-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_apply`, `neg_eq_zero`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (6): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `Continuous.clm_apply`, `fderiv_fun_mul`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (7): `Continuous.locallyIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.integral_add`, `PiLp.volume_preserving_toLp`
- Mathlib.Order (1): `Set.Ioc_subset_Icc_self`
- Mathlib.Topology (5): `Continuous.comp`, `Continuous.mul`, `ContinuousLinearEquiv.continuous`, `continuous_const`, `isCompact_univ_pi`

The proof also uses 210 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
