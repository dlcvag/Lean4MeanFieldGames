---
note: "Exists-Strong-VI-Of-Regularized-Strong-VI"
lean_digest: "sha256:4bd9f64815e8414f6ddc01c5272d7fa7b2120e64f730d19de1f258bc5c927fe0"
---

<!-- generated:start -->
# Proof of Existence of a strong variational inequality solution from bounded regularized strong solutions

The record of the Lean proof of [[Exists-Strong-VI-Of-Regularized-Strong-VI]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi`, in `AnalysisBase.Monotone.VanishingRegularization`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Hemicontinuous-Operator]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Eberlein-Smulian-Sequential]]
- [[Mazur-Tail]]
- [[Minty-Lemma]]
- [[Weak-VI-Of-Regularized-Strong-VI]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `convexHull_min`, `isBounded_iff_forall_norm_le`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LT.lt.le`, `StrictMono.tendsto_atTop`
- Mathlib.Topology (1): `IsClosed.mem_of_tendsto`

The proof also uses 80 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
