---
note: "Norm-Continuity-Implies-Hemicontinuity"
lean_digest: "sha256:2c41dae743dbf1a4addbe64e705c2968218c521ea0bdc0563eb460d25ccbfdfc"
---

<!-- generated:start -->
# Proof of Norm continuity implies hemicontinuity

The record of the Lean proof of [[Norm-Continuity-Implies-Hemicontinuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn`, in `AnalysisBase.Monotone.OperatorCalculus`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Hemicontinuous-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `sub_add_cancel`, `sub_nonneg`
- Mathlib.Analysis (3): `ContinuousOn.clm_apply`, `convex_convexHull`, `subset_convexHull`
- Mathlib.Topology (8): `Continuous.add`, `Continuous.continuousOn`, `Continuous.smul`, `Continuous.sub`, `ContinuousOn.comp`, `continuousOn_const`, `continuous_const`, `continuous_id`

The proof also uses 56 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
