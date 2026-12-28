---
note: "Projection-Onto-Convex-Set-Complex"
lean_digest: "sha256:3f5e6831f105627bbb954232fb02036807ddb7dcfbccd0f56545b3a5155bebbd"
---

<!-- generated:start -->
# Proof of Projection onto a closed convex set in a complex Hilbert space

The record of the Lean proof of [[Projection-Onto-Convex-Set-Complex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_unique_norm_sub_eq_iInf_complex`, in `AnalysisBase.FunctionalAnalysis.ComplexHilbert`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `add_zero`, `neg_eq_zero`, `neg_zero`, `pow_eq_zero_iff`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `two_ne_zero`, `zero_add`
- Mathlib.Analysis (7): `RCLike.ofReal_pow`, `exists_norm_eq_iInf_of_complete_convex`, `inner_neg_right`, `inner_self_eq_norm_sq_to_K`, `inner_sub_left`, `norm_eq_iInf_iff_real_inner_le_zero`, `norm_eq_zero`
- Mathlib.Basic (3): `Complex.neg_re`, `Complex.ofReal_re`, `Complex.sub_re`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (2): `le_antisymm`, `le_of_not_gt`
- Mathlib.Topology (1): `IsClosed.isComplete`

The proof also uses 168 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
