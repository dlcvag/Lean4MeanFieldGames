---
note: "Convex-Second-Derivative-Symmetric-Nonneg"
lean_digest: "sha256:93a52edb42290ef04f1262addc54027334d035c39f74b26fbbac575b17efee56"
---

<!-- generated:start -->
# Proof of Symmetry and positive semidefiniteness of the Hessian of a $C^2$ convex function

The record of the Lean proof of [[Convex-Second-Derivative-Symmetric-Nonneg]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn`, in `AnalysisBase.Convex.ConvexGradientBound`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `add_zero`, `inv_nonneg`, `mul_nonneg`, `mul_one`, `one_smul`, `sub_nonneg`, `two_ne_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (18): `ContDiff.contDiffAt`, `ContDiff.differentiable`, `ContDiff.differentiable_one`, `ContDiff.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContinuousLinearMap.hasFDerivAt`, `ConvexOn.monotoneOn_deriv`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp_hasDerivAt`, `convex_univ`, `hasDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (3): `Nat.cast_one`, `Set.mem_univ`, `eq_natCast`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (3): `Filter.mem_of_superset`, `LT.lt.le`, `Set.mem_Ioi`
- Mathlib.Topology (2): `ge_of_tendsto`, `self_mem_nhdsWithin`

The proof also uses 256 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
