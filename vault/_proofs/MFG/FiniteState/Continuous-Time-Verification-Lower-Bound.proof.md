---
note: "Continuous-Time-Verification-Lower-Bound"
lean_digest: "sha256:04e0f90e7d3611a9e36d11e03080e041e35cda4cd98f3a8e75cac6e75eb0adfe"
---

<!-- generated:start -->
# Proof of Continuous-time Hamilton–Jacobi verification lower bound

The record of the Lean proof of [[Continuous-Time-Verification-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.FiniteState.verification_le_cost_of_hj_solution`, in `MFG.FiniteState.Verification`

## Prerequisites

### Used in the statement

- [[Finite-State-Difference-Vector]]
- [[Finite-State-Kolmogorov-Solution]]
- [[Markov-Transition-Rate-Matrix]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Kolmogorov-Positivity-Preservation]]
- [[Markov-Rate-Matrix-Weak-Generator-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_neg_distrib`, `add_comm`, `mul_add`, `mul_nonneg`, `neg_mul`, `one_mul`
- Mathlib.Analysis (6): `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.fun_mul`, `HasDerivWithinAt.fun_sum`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `enorm_ne_top`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (2): `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico`
- Mathlib.Order (4): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `le_of_not_gt`
- Mathlib.Topology (1): `Ioo_mem_nhdsGT`

The proof also uses 163 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
