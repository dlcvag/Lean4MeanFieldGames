---
note: "Browder-Minty-Surjective"
lean_digest: "sha256:8227ab182bbeee8151dd9cafde404016080b48fc65cd48fd94b3ecbb81f7fa59"
---

<!-- generated:start -->
# Proof of Browder–Minty surjectivity theorem

The record of the Lean proof of [[Browder-Minty-Surjective]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.browder_minty_surjective`, in `AnalysisBase.Monotone.BrowderMinty`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]
- [[Hemicontinuous-Operator]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Strong-VI-Reflexive]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `add_sub_cancel_left`, `add_zero`, `map_neg`, `neg_zero`, `sub_apply`, `sub_eq_zero`, `sub_neg_eq_add`, `sub_sub_sub_cancel_right`, `zero_add`, `zero_apply`
- Mathlib.Analysis (1): `convex_univ`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Topology (4): `ContinuousLinearMap.ext`, `ContinuousOn.sub`, `continuousOn_const`, `isClosed_univ`

The proof also uses 157 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
