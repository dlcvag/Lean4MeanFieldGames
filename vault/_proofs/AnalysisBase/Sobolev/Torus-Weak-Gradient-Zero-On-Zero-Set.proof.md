---
note: "Torus-Weak-Gradient-Zero-On-Zero-Set"
lean_digest: "sha256:15af3ae4fbb9d0cdc29fdbe069c801f1d1bf728b88fb04afeef3b647c3136c80"
---

<!-- generated:start -->
# Proof of Torus weak derivatives vanish on the zero set

The record of the Lean proof of [[Torus-Weak-Gradient-Zero-On-Zero-Set]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero`, in `AnalysisBase.Sobolev.TorusLattice`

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

- Mathlib.Algebra (7): `map_neg`, `map_sub`, `max_zero_sub_max_neg_zero_eq_self`, `neg_zero`, `one_smul`, `sub_zero`, `zero_add`
- Mathlib.Analysis (1): `AddCircle.volume_eq_smul_haarAddCircle`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (23): `AddCircle.measurePreserving_mk`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Lp.coeFn_neg`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.sup`, `MeasureTheory.MemLp.zero`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (5): `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `lt_self_iff_false`

The proof also uses 216 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
