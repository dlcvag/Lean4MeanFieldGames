---
note: "AG-Relaxation-Identity"
lean_digest: "sha256:d17277fcf47e168c8ddf5e549786bf1339a1d0ce0d1320920ab8ca63a71a1dab"
---

<!-- generated:start -->
# Proof of The relaxation identity (Theorem 5.6)

The record of the Lean proof of [[AG-Relaxation-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.relaxation_identity_min`, in `Papers.AshrafyanGomes2026.Headline`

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
- [[AG-Extended-Energy-B]]
- [[AG-W11-Convergence]]
- [[AG-Relaxation-Energy]]

### Used only in the proof

- [[Notation]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]
- [[AG-TD2-Weak-Star]]

## Theorems used in the proof

- [[AG-Energy-Reading]]
- [[AG-Relaxed-Closedness]]
- [[AG-Strict-Recovery]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `inv_pos_of_pos`
- Mathlib.Analysis (1): `Real.pi_pos`
- Mathlib.Basic (7): `ENNReal.add_lt_top`, `ENNReal.coe_lt_top`, `ENNReal.le_of_forall_pos_le_add`, `ENNReal.lt_add_right`, `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_ne_top`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (23): `Filter.Eventually.frequently`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.extraction_of_frequently_atTop`, `Filter.frequently_lt_of_liminf_lt`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_le_of_frequently_le'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `StrictMono.tendsto_atTop`, `iInf_le_of_le`, `iInf₂_le`, `iInf₂_le_of_le`, `le_antisymm`, `le_iInf`, `le_iInf₂`, `le_rfl`, `le_top`, `lt_top_iff_ne_top`, `not_le`, `not_lt`, `top_le_iff`
- Mathlib.Topology (2): `Filter.Tendsto.liminf_eq`, `ge_of_tendsto'`

The proof also uses 116 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
