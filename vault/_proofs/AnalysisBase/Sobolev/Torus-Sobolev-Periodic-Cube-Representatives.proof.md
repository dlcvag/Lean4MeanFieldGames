---
note: "Torus-Sobolev-Periodic-Cube-Representatives"
lean_digest: "sha256:384eb64f7b75df92b3918668d149acef74768eef969a59b551adcafd1a518cc5"
---

<!-- generated:start -->
# Proof of Periodic measurable cube representatives for torus Sobolev elements

The record of the Lean proof of [[Torus-Sobolev-Periodic-Cube-Representatives]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.exists_periodic_cube_representatives`, in `AnalysisBase.Sobolev.TorusCube`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Cube-Torus-Integrability]]
- [[Cube-Torus-Lp-Membership]]
- [[Cube-Torus-Weak-Derivative-Equivalence]]
- [[Cube-Torus-Quotient-Round-Trip]]
- [[Torus-Sobolev-Graph-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `add_zero`, `mul_one`
- Mathlib.Data (1): `zsmul_eq_mul`
- Mathlib.MeasureTheory (8): `AddCircle.measurable_mk'`, `Measurable.comp`, `Measurable.of_eval`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.StronglyMeasurable.measurable`, `measurable_pi_apply`
- Mathlib.Order (1): `Filter.Eventually.of_forall`
- Mathlib.Topology (2): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`

The proof also uses 149 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
