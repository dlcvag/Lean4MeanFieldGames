---
note: "Torus-Weak-Derivative-Translation"
lean_digest: "sha256:333fb600a680f2bd6fed23c8cffcd595305f6cc84bd4d3a4af059b8666e8304f"
---

<!-- generated:start -->
# Proof of Translation of torus weak derivatives

The record of the Lean proof of [[Torus-Weak-Derivative-Translation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_translate`, in `AnalysisBase.Sobolev.Torus`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Weak-Derivative]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Torus-Weak-Derivative-Haar-Converse]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `add_neg_cancel_right`, `add_right_comm`, `mul_one`, `neg_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (7): `ContDiff.add`, `ContDiff.comp`, `PiLp.ext`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`
- Mathlib.Data (2): `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (7): `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.measurePreserving_add_right`, `PiLp.volume_preserving_toLp`
- Mathlib.Topology (2): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`

The proof also uses 219 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
