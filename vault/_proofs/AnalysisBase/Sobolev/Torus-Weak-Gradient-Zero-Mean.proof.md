---
note: "Torus-Weak-Gradient-Zero-Mean"
lean_digest: "sha256:1b840a431c9b86989acf95e96539387a05d9b17763d033b450ad1e5691cc7d13"
---

<!-- generated:start -->
# Proof of Torus weak derivatives have zero mean

The record of the Lean proof of [[Torus-Weak-Gradient-Zero-Mean]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero`, in `AnalysisBase.Sobolev.Torus`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `mul_one`, `neg_eq_zero`, `neg_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `zero_add`, `zero_apply`
- Mathlib.Analysis (5): `PiLp.ext`, `UnitAddTorus.integral_preimage`, `contDiff_const`, `fderiv_comp_add_right`, `fderiv_fun_const`
- Mathlib.Data (2): `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (5): `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.integral_zero`, `PiLp.volume_preserving_toLp`
- Mathlib.Topology (2): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`

The proof also uses 211 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
