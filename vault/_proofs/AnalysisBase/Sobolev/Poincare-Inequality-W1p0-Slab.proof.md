---
note: "Poincare-Inequality-W1p0-Slab"
lean_digest: "sha256:2148e41dcb2456142efc9f87fe2502a5e0b9571e3331b8d37683764a0a046457"
---

<!-- generated:start -->
# Proof of Poincaré's inequality on $W^{1,p}_0(\Omega)$ for $\Omega$ in a slab

The record of the Lean proof of [[Poincare-Inequality-W1p0-Slab]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.w1p0_norm_value_le_gradient_of_subset_slab`, in `AnalysisBase.Sobolev.BrezisCrosswalk`
- `AnalysisBase.Sobolev.w1p0_norm_value_le_gradient_of_isBounded`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `abs_le`
- Mathlib.Analysis (2): `PiLp.norm_apply_le`, `mem_closedBall_zero_iff`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (4): `LE.le.trans`, `le_max_left`, `le_max_right`, `le_of_not_gt`
- Mathlib.Topology (1): `Bornology.IsBounded.subset_closedBall`
- TauCeti.Analysis (1): `TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab`

The proof also uses 197 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
