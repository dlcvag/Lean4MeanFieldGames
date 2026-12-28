---
note: "Continuous-Time-Verification-Optimal-Feedback-Equality"
lean_digest: "sha256:e15c7724c005afb4b12deac549eebf6ee942e19bbc03483080ce071636e020db"
---

<!-- generated:start -->
# Proof of Continuous-time Hamilton–Jacobi verification equality

The record of the Lean proof of [[Continuous-Time-Verification-Optimal-Feedback-Equality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.FiniteState.verification_eq_cost_of_optimal_feedback`, in `MFG.FiniteState.Verification`

## Prerequisites

### Used in the statement

- [[Finite-State-Difference-Vector]]
- [[Finite-State-Kolmogorov-Solution]]
- [[Markov-Transition-Rate-Matrix]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Markov-Rate-Matrix-Weak-Generator-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_neg_distrib`, `mul_add`, `mul_neg`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (7): `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.fun_mul`, `HasDerivWithinAt.fun_sum`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `enorm_ne_top`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (4): `MeasureTheory.IntegrableOn.neg`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegral.integral_neg`, `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico`
- Mathlib.Order (4): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `le_rfl`
- Mathlib.Topology (1): `Ioo_mem_nhdsGT`

The proof also uses 173 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
