---
note: "Cube-Torus-Weak-Derivative-Equivalence"
lean_digest: "sha256:7f71d70129f0e248a0d7ef4f07ec0a424aa06db6bee7b275b07dfe7c561b1bd7"
---

<!-- generated:start -->
# Proof of Equivalence of weak derivatives on the cube and the torus

The record of the Lean proof of [[Cube-Torus-Weak-Derivative-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff`, in `AnalysisBase.Sobolev.TorusCube`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Torus-Weak-Derivative]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Smooth-Periodic-Cube-Smoothness]]
- [[Smooth-Periodic-Cube-Derivatives]]
- [[Cube-Test-To-Smooth-Periodic]]
- [[Cube-Torus-Bochner-Integral]]
- [[Cube-Torus-Integrability]]
- [[Cube-Torus-Lp-Membership]]
- [[Smooth-Periodic-Cube-Periodicity]]
- [[Torus-Weak-Derivative-Haar-Converse]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `mul_one`, `neg_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (3): `PiLp.ext`, `UnitAddTorus.integral_preimage`, `fderiv_comp_add_right`
- Mathlib.Data (2): `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (5): `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.memLp_one_iff_integrable`, `PiLp.volume_preserving_toLp`
- Mathlib.Topology (2): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`

The proof also uses 190 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
