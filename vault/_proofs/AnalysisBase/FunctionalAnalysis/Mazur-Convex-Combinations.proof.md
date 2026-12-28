---
note: "Mazur-Convex-Combinations"
lean_digest: "sha256:5cbc895ca66d28f26771213f0f4cebec34522f801b8eebaf9faae8ef2566bb89"
---

<!-- generated:start -->
# Proof of Mazur's Lemma via Convex Combinations

The record of the Lean proof of [[Mazur-Convex-Combinations]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_tendsto_convexHull_of_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.MazurComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `LinearEquiv.injective`
- Mathlib.Analysis (4): `SeparatingDual.exists_separating_of_ne`, `closedConvexHull_eq_closure_convexHull`, `subset_convexHull`, `toWeakSpace_closedConvexHull_eq`
- Mathlib.Basic (1): `DFunLike.congr_fun`
- Mathlib.Data (1): `Function.Injective.mem_set_image`
- Mathlib.Order (1): `Filter.Eventually.of_forall`
- Mathlib.Topology (3): `WeakBilin.tendsto_iff_forall_eval_tendsto`, `mem_closure_iff_seq_limit`, `mem_closure_of_tendsto`

The proof also uses 121 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
