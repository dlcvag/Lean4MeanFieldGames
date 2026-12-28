---
note: "Torus-Sobolev-Exponent-Monotonicity"
lean_digest: "sha256:a42b9e99ea244abd9d3251c6d36f7f2a8310b8bff03bbfc40ff19e848b8e267a"
---

<!-- generated:start -->
# Proof of Exponent monotonicity of torus Sobolev spaces

The record of the Lean proof of [[Torus-Sobolev-Exponent-Monotonicity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_sobolev_mono_exponent`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Sobolev-Graph-Norm]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Pi.add_apply`, `Pi.smul_apply`, `one_mul`, `one_smul`, `zero_add`
- Mathlib.Analysis (3): `AddCircle.volume_eq_smul_haarAddCircle`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `ENNReal.toReal_mono`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (20): `AddCircle.measurePreserving_mk`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`
- Mathlib.Order (6): `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `max_le`

The proof also uses 204 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
