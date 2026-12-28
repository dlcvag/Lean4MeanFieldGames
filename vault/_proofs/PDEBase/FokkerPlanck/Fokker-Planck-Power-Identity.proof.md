---
note: "Fokker-Planck-Power-Identity"
lean_digest: "sha256:13dd7ac6d4ae8aaa9f50782c9f2363fa356cdea240c881f66bf15244f36b5d4d"
---

<!-- generated:start -->
# Proof of Power identity for the Fokker–Planck equation, drift form

The record of the Lean proof of [[Fokker-Planck-Power-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.fokker_planck_power_identity`, in `PDEBase.FokkerPlanck.PowerIteration`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Fokker-Planck-Entropy-Dissipation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `div_one`, `mul_one`, `mul_pow`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sq`, `sq_abs`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`
- Mathlib.Analysis (15): `ContDiff.differentiable`, `ContDiffAt.contDiffWithinAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasFDerivAt.fderiv`, `Real.contDiffAt_rpow_const_of_ne`, `Real.hasDerivAt_rpow_const`, `Real.norm_eq_abs`, `Real.rpow_add`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `norm_smul`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (2): `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`, `Set.mem_Ioi`, `ne_of_gt`
- Mathlib.Topology (1): `Ioi_mem_nhds`

The proof also uses 361 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
