---
note: "Subgradient-Field-Uniform-Convexity"
lean_digest: "sha256:3da778269f56a7d37cded79b05faed8f23d91b3fb426bd66c64881a7b76d4ff1"
---

<!-- generated:start -->
# Proof of Convexity inequalities from a subgradient field

The record of the Lean proof of [[Subgradient-Field-Uniform-Convexity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.uniform_convex_of_subgradient`, in `AnalysisBase.Convex.GradientQuadraticBounds`
- `AnalysisBase.Convex.convexOn_of_subgradient`, in `AnalysisBase.Convex.GradientQuadraticBounds`
- `AnalysisBase.Convex.uniform_convex_snd_of_strongMonotone`, in `AnalysisBase.Convex.GradientQuadraticBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]

## Theorems used in the proof

- [[Strongly-Monotone-Derivative-Tangent-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `add_zero`, `map_add`, `map_sub`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pow`, `neg_eq_zero`, `smul_eq_mul`, `sq_abs`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_div`
- Mathlib.Analysis (2): `convex_univ`, `norm_smul`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (1): `le_of_not_gt`

The proof also uses 243 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
