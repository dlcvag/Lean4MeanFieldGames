---
note: "Volume-Perspective-Second-Derivative"
lean_digest: "sha256:19735063d5096df68bfe02e1eef3afcde48cb86fb07fad8c6b8c5dfd6b5ecf6e"
---

<!-- generated:start -->
# Proof of Second derivative of the volume perspective

The record of the Lean proof of [[Volume-Perspective-Second-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.deriv2_volumePerspective`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `div_one`, `mul_neg`, `mul_one`, `neg_mul`, `one_div`, `one_div_pos`, `one_mul`, `one_ne_zero`, `zpow_natCast`, `zpow_neg`
- Mathlib.Analysis (13): `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContDiffOn.deriv_of_isOpen`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.fun_mul`, `HasDerivAt.fun_sub`, `hasDerivAt_id`, `hasDerivAt_inv`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (4): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne'`, `ne_of_gt`
- Mathlib.Topology (2): `IsOpen.mem_nhds`, `isOpen_Ioi`

The proof also uses 226 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
