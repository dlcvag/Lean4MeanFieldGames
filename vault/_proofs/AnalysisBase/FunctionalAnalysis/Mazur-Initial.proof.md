---
note: "Mazur-Initial"
lean_digest: "sha256:79e63b1310399896ce7b4e187845cb4b91a37206510695e5b46f4537961cfa7a"
---

<!-- generated:start -->
# Proof of Mazur's lemma with initial segments

The record of the Lean proof of [[Mazur-Initial]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_initial_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.WeakClosure`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mazur-Tail]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (6): `Directed.convex_iUnion`, `Set.Finite.isCompact_convexHull`, `convexHull_min`, `convexHull_mono`, `convex_convexHull`, `subset_convexHull`
- Mathlib.Data (3): `Set.Finite.image`, `Set.image_mono`, `Set.image_subset_range`
- Mathlib.Order (9): `Filter.Eventually.exists`, `Filter.Tendsto.eventually`, `Monotone.directed_le`, `Set.Iic_subset_Iic`, `Set.finite_Iic`, `Set.mem_Iic`, `Set.mem_iUnion`, `le_rfl`, `lt_of_le_of_lt`
- Mathlib.Topology (7): `Continuous.continuousOn`, `Continuous.dist`, `IsCompact.exists_isMinOn`, `Metric.ball_mem_nhds`, `Metric.tendsto_atTop`, `continuous_const`, `continuous_id`

The proof also uses 82 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
