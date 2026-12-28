---
note: "Coercive-Operator-Plus-Monotone"
lean_digest: "sha256:2221e4e606387c04ce3517503efb844a0571d7ab0c9cdb110785addb0c357553"
---

<!-- generated:start -->
# Proof of Coercivity under adding a monotone operator

The record of the Lean proof of [[Coercive-Operator-Plus-Monotone]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.IsCoerciveOperator.add_monotone`, in `AnalysisBase.Monotone.OperatorCalculus`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `add_apply`, `add_div`, `add_sub_add_comm`, `div_nonneg`, `le_add_of_nonneg_right`
- Mathlib.Analysis (1): `norm_nonneg`
- Mathlib.Order (5): `Filter.mem_inf_of_right`, `Filter.mem_principal_self`, `Filter.mp_mem`, `Filter.tendsto_atTop_mono'`, `Filter.univ_mem'`

The proof also uses 57 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
