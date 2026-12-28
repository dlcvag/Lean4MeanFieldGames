---
note: "Torus-Weak-Derivative-Haar-Converse"
lean_digest: "sha256:8b4da4d4afc7ce16c51dcc61570eda96776e09a56ed835bdcaf471f7481cebd6"
---

<!-- generated:start -->
# Proof of Torus weak derivatives from Haar integrals

The record of the Lean proof of [[Torus-Weak-Derivative-Haar-Converse]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq`, in `AnalysisBase.Sobolev.Torus`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `mul_one`, `neg_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (3): `PiLp.ext`, `UnitAddTorus.integral_preimage`, `fderiv_comp_add_right`
- Mathlib.Data (2): `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (4): `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.MeasurePreserving.integral_comp`, `PiLp.volume_preserving_toLp`
- Mathlib.Topology (2): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`

The proof also uses 179 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
