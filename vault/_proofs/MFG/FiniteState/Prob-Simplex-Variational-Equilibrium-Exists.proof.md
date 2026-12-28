---
note: "Prob-Simplex-Variational-Equilibrium-Exists"
lean_digest: "sha256:570c5d33d546c18c30e35a37e363337c545d9a02d91aefa4f3afd68b8942ca03"
---

<!-- generated:start -->
# Proof of Existence of a variational equilibrium on the finite-state probability simplex

The record of the Lean proof of [[Prob-Simplex-Variational-Equilibrium-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.FiniteState.exists_probSimplex_variational_equilibrium`, in `MFG.FiniteState.Existence`

## Prerequisites

### Used in the statement

- [[Finite-State-Lasry-Lions-Monotone-On]]
- [[Finite-State-Probability-Simplex]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Hemicontinuous-Operator]]
- [[Monotone-Operator]]

## Theorems used in the proof

- [[Minty-Lemma]]
- [[ProbSimplex-Compact-And-Convex]]
- [[Weak-VI-Polytope]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_pi_single'`, `Finset.sum_sub_distrib`, `Pi.single_apply`, `Pi.single_congr`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `mul_ite`, `mul_one`, `smul_apply`, `sub_add_cancel`, `sub_apply`, `sub_mul`, `sub_nonneg`, `sum_apply`
- Mathlib.Analysis (4): `Convex.sum_mem`, `convexHull_min`, `convex_convexHull`, `subset_convexHull`
- Mathlib.Data (7): `Finset.Nonempty.image`, `Finset.mem_coe`, `Finset.mem_image`, `Finset.mem_image_of_mem`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Set.Subset.antisymm`
- Mathlib.Topology (10): `Continuous.comp_continuousOn`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.mul`, `ContinuousOn.smul`, `ContinuousOn.sub`, `continuousOn_const`, `continuousOn_finsetSum`, `continuousOn_id`, `continuous_apply`

The proof also uses 141 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
