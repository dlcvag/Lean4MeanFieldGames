---
note: "Convex-Negative-Power-Product"
lean_digest: "sha256:adc1b7610c22be07e30bf89dc9f3ff9ee458857a1544b8244015e677c5ab041f"
---

<!-- generated:start -->
# Proof of Convexity of a product of nonpositive powers

The record of the Lean proof of [[Convex-Negative-Power-Product]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convexOn_rpow_mul_rpow`, in `AnalysisBase.Convex.PowerProduct`
- `AnalysisBase.Convex.convexOn_prod_rpow_pi`, in `AnalysisBase.Convex.PowerProduct`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Fin.prod_univ_two`, `Finset.mul_sum`, `Finset.prod_congr`, `Finset.sum_add_distrib`, `Finset.sum_le_sum`, `mul_comm`, `mul_le_mul_of_nonpos_left`
- Mathlib.Analysis (12): `Convex.prod`, `ConvexOn.comp_linearMap`, `ConvexOn.congr`, `ConvexOn.subset`, `Real.exp_le_exp`, `Real.exp_sum`, `Real.rpow_def_of_pos`, `StrictConcaveOn.concaveOn`, `convexOn_exp`, `convex_Ioi`, `convex_pi`, `strictConcaveOn_log_Ioi`
- Mathlib.Data (4): `Matrix.cons_val_fin_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`
- Mathlib.Order (1): `le_of_not_gt`

The proof also uses 196 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
