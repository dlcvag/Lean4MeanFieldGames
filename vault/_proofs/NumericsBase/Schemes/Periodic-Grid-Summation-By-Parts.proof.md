---
note: "Periodic-Grid-Summation-By-Parts"
lean_digest: "sha256:4a4ce4bd8ed1741512b2e7ce6836e2d7600372e2e3f653fa07926dd79ccc4d30"
---

<!-- generated:start -->
# Proof of Summation by parts on the periodic grid

The record of the Lean proof of [[Periodic-Grid-Summation-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.periodicBackwardDiff_forwardDiff_comm`, in `NumericsBase.Schemes.PeriodicGridPoincare`
- `NumericsBase.Schemes.periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`, in `NumericsBase.Schemes.PeriodicGridPoincare`
- `NumericsBase.Schemes.periodicGridInner_backwardDiff`, in `NumericsBase.Schemes.PeriodicGridPoincare`
- `NumericsBase.Schemes.periodicGridInner_forwardDiff`, in `NumericsBase.Schemes.PeriodicGridPoincare`
- `NumericsBase.Schemes.periodicGridInner_neg_laplacian`, in `NumericsBase.Schemes.PeriodicGridPoincare`
- `NumericsBase.Schemes.periodicGridInner_backwardDiff_self`, in `NumericsBase.Schemes.PeriodicGridPoincare`

## Prerequisites

### Used in the statement

- [[Periodic-Fokker-Planck-Scheme]]
- [[Periodic-Grid-Difference-Operators]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Equiv.sum_comp`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `Nat.cast_ne_zero`, `add_sub_cancel_right`, `div_one`, `mul_comm`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_neg`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`

The proof also uses 197 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
