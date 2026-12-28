---
note: "Max-Principle-Second-Order-Comparison"
lean_digest: "sha256:fac5d14cffe96681d951fe2244f9d2c12b26834cd23d082f8657646df5c02e93"
---

<!-- generated:start -->
# Proof of Maximum principle for h'' at least mu^2 h on an interval

The record of the Lean proof of [[Max-Principle-Second-Order-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.max_principle_ode`, in `AnalysisBase.TimeSpaces.SinhComparison`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `add_sub_cancel`, `div_nonpos_of_nonpos_of_nonneg`, `mul_inv_cancel_left₀`, `mul_pos`, `pow_pos`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_zero`
- Mathlib.Analysis (5): `DifferentiableAt.hasDerivAt`, `DifferentiableWithinAt.differentiableAt`, `HasDerivAt.tendsto_slope_zero_right`, `IsLocalMax.deriv_eq_zero`, `exists_hasDerivAt_eq_slope`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (16): `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.left_mem_Icc`, `Set.mem_Ioi`, `le_rfl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (15): `Continuous.continuousAt`, `Continuous.fun_sub`, `ContinuousAt.tendsto`, `ContinuousOn.mono`, `Ioi_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsLocalMax.eq_1`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id'`, `isOpen_Ioo`, `mem_nhdsGT_iff_exists_Ioo_subset`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_nhdsWithin_iff`

The proof also uses 233 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
