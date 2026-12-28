---
note: "Brownian-Motion-Coordinates"
lean_digest: "sha256:b0822fa0e9a3da8eb2cc7ecaf3114a714971cb4d76e1919e4aaf4812ad8fd1a4"
---

<!-- generated:start -->
# Proof of The coordinates of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Coordinates]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isPreBrownianMotion_of_measure_forall_mem_eq_lintegral`, in `AnalysisBase.Stochastic.BrownianMotionCoordinates`
- `AnalysisBase.Stochastic.isBrownianMotion_of_measure_forall_mem_eq_lintegral`, in `AnalysisBase.Stochastic.BrownianMotionCoordinates`
- `AnalysisBase.Stochastic.isPreBrownianMotion_iff_measure_forall_mem_eq_lintegral`, in `AnalysisBase.Stochastic.BrownianMotionCoordinates`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-Lintegral]]
- [[Transition-Density]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Brownian-Motion-Finite-Dimensional-Laws]]
- [[Brownian-Motion-Existence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `pos_iff_ne_zero`
- Mathlib.Data (5): `Fin.cons_succ`, `Finset.mem_filter`, `Set.ext`, `Set.mem_univ`, `Set.pi_univ`
- Mathlib.MeasureTheory (19): `Continuous.measurable`, `Finset.measurable_restrict`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.of_eval`, `Measurable.sub_const`, `MeasurableSet.univ`, `MeasurableSet.univ_pi`, `MeasureTheory.IsProjectiveLimit.unique`, `MeasureTheory.Measure.isProbabilityMeasure_map_iff`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_congr`, `MeasureTheory.Measure.map_map`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ext_of_generate_finite`, `generateFrom_pi`, `isPiSystem_pi`, `measurable_const`, `measurable_pi_apply`
- Mathlib.Order (5): `Filter.mp_mem`, `Filter.univ_mem'`, `Fin.strictMono_cons`, `OrderIso.apply_symm_apply`, `OrderIso.strictMono`
- Mathlib.Probability (1): `ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map`

The proof also uses 147 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
