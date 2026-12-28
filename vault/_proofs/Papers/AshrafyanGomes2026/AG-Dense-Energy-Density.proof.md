---
note: "AG-Dense-Energy-Density"
lean_digest: "sha256:ce1d417d643dacaec83b206be20637d918604c6f4f85165b533617b6a6fe4670"
---

<!-- generated:start -->
# Proof of Pointwise energy identities for the dense flow (Section 4.2)

The record of the Lean proof of [[AG-Dense-Energy-Density]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.charpoly_symVelGrad`, in `Papers.AshrafyanGomes2026.CollisionIntegral`
- `CrowdCollision.collisionIntegral_symVelGrad`, in `Papers.AshrafyanGomes2026.CollisionIntegral`
- `CrowdCollision.sum_sq_symVelGrad`, in `Papers.AshrafyanGomes2026.CollisionIntegral`

## Prerequisites

### Used in the statement

- [[AG-Unit-Vector]]
- [[AG-Collision-Integral]]
- [[AG-Symmetric-Velocity-Gradient]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[AG-Traceless-Collision-Integral]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Even.neg_pow`, `Even.pow_nonneg`, `Fin.sum_univ_two`, `Finset.sum_congr`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Polynomial.C_0`, `Polynomial.C_mul`, `Polynomial.C_neg`, `add_neg_cancel`, `add_nonneg`, `even_two_mul`, `mul_neg`, `neg_add_rev`, `neg_neg`, `sub_zero`
- Mathlib.Analysis (3): `Real.mul_self_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq`
- Mathlib.Data (2): `Matrix.cons_val_fin_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (5): `Matrix.charpoly_fin_two`, `Matrix.cons_val'`, `Matrix.det_fin_two`, `Matrix.ext`, `Matrix.trace_fin_two`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
