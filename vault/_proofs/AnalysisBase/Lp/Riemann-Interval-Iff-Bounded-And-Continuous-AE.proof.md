---
note: "Riemann-Interval-Iff-Bounded-And-Continuous-AE"
lean_digest: "sha256:dedfbc99fdf9564b0ad51e771365b82b51edbd14ae096aeed0ef6480cf27370d"
---

<!-- generated:start -->
# Proof of Riemann integrability on an interval, unconditional form of Lebesgue's criterion

The record of the Lean proof of [[Riemann-Interval-Iff-Bounded-And-Continuous-AE]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.riemannIntegrable_iff_isBounded_and_continuousWithinAt_ae`, in `AnalysisBase.Lp.RiemannLebesgue`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Box-Lebesgue-Criterion-Riemann-Integrability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Basic (1): `Unique.forall_iff`
- Mathlib.Data (3): `Set.ext`, `Set.image_comp`, `Set.mem_preimage`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.MeasureTheory (6): `MeasurableEmbedding.ae_map_iff`, `MeasurableEquiv.image_preimage`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.ae.congr_simp`, `MeasureTheory.volume_preserving_funUnique`, `measurableSet_Icc`
- Mathlib.Order (2): `Pi.le_def`, `Set.mem_Icc`
- Mathlib.Topology (3): `Continuous.continuousWithinAt`, `ContinuousWithinAt.comp`, `Homeomorph.continuous`

The proof also uses 75 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
