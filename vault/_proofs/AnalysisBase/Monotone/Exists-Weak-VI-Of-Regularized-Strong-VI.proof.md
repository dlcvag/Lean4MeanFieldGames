---
note: "Exists-Weak-VI-Of-Regularized-Strong-VI"
lean_digest: "sha256:a3d00e124fc7737412ec5ea4061f275437839cdde90ee5e76bb7a6cbe3061874"
---

<!-- generated:start -->
# Proof of Existence of a weak variational inequality solution from bounded regularized strong solutions

The record of the Lean proof of [[Exists-Weak-VI-Of-Regularized-Strong-VI]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Eberlein-Smulian-Sequential]]
- [[Mazur-Tail]]
- [[Weak-VI-Of-Regularized-Strong-VI]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `convexHull_min`, `isBounded_iff_forall_norm_le`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LT.lt.le`, `StrictMono.tendsto_atTop`
- Mathlib.Topology (1): `IsClosed.mem_of_tendsto`

The proof also uses 80 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
