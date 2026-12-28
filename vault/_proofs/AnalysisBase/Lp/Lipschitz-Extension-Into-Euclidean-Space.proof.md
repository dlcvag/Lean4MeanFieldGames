---
note: "Lipschitz-Extension-Into-Euclidean-Space"
lean_digest: "sha256:65cd1d3814880bfaa0f2cd68f7e31967b054308dbc3222648267fa5b4af56081"
---

<!-- generated:start -->
# Proof of Extension of Lipschitz mappings into Euclidean space

The record of the Lean proof of [[Lipschitz-Extension-Into-Euclidean-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_lipschitzWith_extension`, in `AnalysisBase.Lp.LipschitzExtension`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `le_of_sq_le_sq`, `mul_nonneg`, `mul_pow`, `nsmul_eq_mul`, `pow_le_pow_left₀`, `sq_nonneg`
- Mathlib.Analysis (5): `EuclideanSpace.dist_eq`, `PiLp.dist_apply_le`, `PiLp.ext`, `Real.coe_sqrt`, `Real.sq_sqrt`
- Mathlib.Basic (2): `NNReal.coe_natCast`, `NNReal.coe_nonneg`
- Mathlib.Data (2): `Fintype.card_fin`, `Nat.cast_nonneg`
- Mathlib.Topology (6): `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.extend_real`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `dist_nonneg`

The proof also uses 112 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
