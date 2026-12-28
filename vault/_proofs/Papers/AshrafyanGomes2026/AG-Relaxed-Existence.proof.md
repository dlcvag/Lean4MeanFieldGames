---
note: "AG-Relaxed-Existence"
lean_digest: "sha256:08c6e6760e08c801e0e0f1005ff8e5f11a085d51d605f01d9db25a77bead762a"
---

<!-- generated:start -->
# Proof of Existence of a minimizer in $\mathcal B$ (Theorem 5.4)

The record of the Lean proof of [[AG-Relaxed-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.relaxed_existence`, in `Papers.AshrafyanGomes2026.RelaxedExistence`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Density]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-A]]
- [[AG-TD2-Variation]]
- [[AG-Class-B]]
- [[AG-Plane]]
- [[AG-Lipschitz-Boundary]]
- [[AG-Dense-Assumptions]]

### Used only in the proof

- [[Notation]]
- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-Disk-Projection]]
- [[AG-Kernel-Projection]]
- [[AG-TD2-Measure]]
- [[AG-TD2-Weak-Star]]
- [[AG-W11-Convergence]]

## Theorems used in the proof

- [[AG-Energy-Reading]]
- [[AG-Relaxed-Closedness]]
- [[AG-Relaxed-Compactness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Right.add_pos_of_nonneg_of_pos`, `add_le_add`, `add_zero`, `div_le_one`, `div_pos`, `inv_pos_of_pos`, `mul_assoc`, `mul_inv_cancel₀`, `mul_le_mul'`, `one_div`, `one_mul`
- Mathlib.Analysis (2): `Real.pi_pos`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (13): `ENNReal.add_lt_top`, `ENNReal.lt_add_right`, `ENNReal.mul_lt_top`, `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.isBounded_ge_of_bot`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_le_liminf`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `StrictMono.tendsto_atTop`, `iInf_lt_iff`, `iInf₂_le`, `le_of_not_gt`, `le_rfl`, `le_trans`, `not_le`, `not_lt`, `top_le_iff`
- Mathlib.Topology (4): `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.liminf_eq`, `tendsto_const_nhds`

The proof also uses 194 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
