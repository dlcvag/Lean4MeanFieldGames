---
note: "Hessian-Nonneg-Of-Convex"
lean_digest: "sha256:0c0d38526061012628e7dfd45674945d571073b87f2522870ce311571b4c46c5"
---

<!-- generated:start -->
# Proof of Positive semidefinite Hessian of a C2 convex function on an open set or a ball

The record of the Lean proof of [[Hessian-Nonneg-Of-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen`, in `AnalysisBase.Convex.HessianTraceInequalities`
- `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_closedBall`, in `AnalysisBase.Convex.HessianTraceInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `add_zero`, `inv_nonneg`, `mul_nonneg`, `mul_one`, `one_ne_zero`, `one_smul`, `sub_nonneg`, `zero_add`, `zero_smul`
- Mathlib.Analysis (21): `ContDiff.contDiffOn`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffOn.contDiffAt`, `Continuous.clm_apply`, `ContinuousLinearMap.hasFDerivAt`, `ConvexOn.monotoneOn_deriv`, `ConvexOn.subset`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp_hasDerivAt`, `closure_ball`, `convex_ball`, `hasDerivAt_id`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `eq_natCast`
- Mathlib.Order (5): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_Ioi`
- Mathlib.Topology (13): `Continuous.add`, `Continuous.smul`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `Metric.ball_subset_closedBall`, `Metric.isOpen_ball`, `closure_minimal`, `continuous_const`, `continuous_id`, `ge_of_tendsto`, `isClosed_le`, `mem_nhdsWithin_of_mem_nhds`, `self_mem_nhdsWithin`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
