---
note: "Sinh-Turnpike-Bound"
lean_digest: "sha256:ba3eae3aeeb51f9b52a64b7ea9e5e3c2cb54804591999a187f90b65318dcee78"
---

<!-- generated:start -->
# Proof of Sinh interpolation (turnpike) bound for V'' at least mu^2 V

The record of the Lean proof of [[Sinh-Turnpike-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.sinh_turnpike_bound`, in `AnalysisBase.TimeSpaces.SinhComparison`
- `AnalysisBase.TimeSpaces.sinh_ratio_le_exp_left`, in `AnalysisBase.TimeSpaces.SinhComparison`
- `AnalysisBase.TimeSpaces.sinh_ratio_le_exp_right`, in `AnalysisBase.TimeSpaces.SinhComparison`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Max-Principle-Second-Order-Comparison]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `IsUnit.div_mul_cancel`, `add_zero`, `div_le_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_sub`, `neg_mul`, `neg_neg`, `one_ne_zero`, `sub_nonpos`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (32): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.sub`, `Differentiable.differentiableOn`, `DifferentiableOn.sub`, `DifferentiableWithinAt.differentiableAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_add`, `HasDerivAt.sub`, `Real.contDiff_cosh`, `Real.contDiff_sinh`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_pos`, `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sinh`, `Real.sinh_eq`, `Real.sinh_pos_iff`, `Real.sinh_zero`, `contDiff_const`, `contDiff_id`, `deriv_fun_sub`, `differentiableOn_congr`, `hasDerivAt_const`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (5): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`
- Mathlib.Topology (4): `Continuous.continuousOn`, `ContinuousOn.sub`, `IsOpen.mem_nhds`, `isOpen_Ioo`

The proof also uses 254 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
