---
note: "Torus-Sobolev-Max"
lean_digest: "sha256:5383c11a2fec80800a88c45d4ff34a86a4603b7e9745116794536ffc3f0892e8"
---

<!-- generated:start -->
# Proof of Maxima of torus Sobolev functions

The record of the Lean proof of [[Torus-Sobolev-Max]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_sobolev_max`, in `AnalysisBase.Sobolev.TorusProducts`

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
- [[Torus-Positive-Part]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `map_neg`, `map_sub`, `min_neg_neg`, `neg_neg`, `one_smul`, `sub_nonneg`, `sub_nonpos`, `sub_sub_cancel`, `sub_zero`, `zero_add`
- Mathlib.Analysis (1): `AddCircle.volume_eq_smul_haarAddCircle`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (22): `AddCircle.measurePreserving_mk`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Lp.coeFn_neg`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.sup`, `MeasureTheory.MemLp.zero`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (10): `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_ge`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`

The proof also uses 279 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
