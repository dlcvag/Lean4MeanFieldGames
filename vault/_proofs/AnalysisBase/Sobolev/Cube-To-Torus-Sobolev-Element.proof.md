---
note: "Cube-To-Torus-Sobolev-Element"
lean_digest: "sha256:7d58eeaa2fda65a6b04d99d6c80b87d805c5109d0a71bde41b71805309c91305"
---

<!-- generated:start -->
# Proof of Constructing a torus Sobolev element from cube data

The record of the Lean proof of [[Cube-To-Torus-Sobolev-Element]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube`, in `AnalysisBase.Sobolev.TorusCube`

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
- [[Torus-Sobolev-Graph-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `one_smul`, `zero_add`
- Mathlib.Analysis (1): `AddCircle.volume_eq_smul_haarAddCircle`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (12): `AddCircle.measurePreserving_mk`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`
- Mathlib.Order (2): `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`

The proof also uses 187 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
