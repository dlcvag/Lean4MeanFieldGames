---
note: "Material-Derivative-Divergence-Commutator"
lean_digest: "sha256:c87a618aceb2fdde1a7eab032f17fb4100499e3f1f470f666f097f69c389c785"
---

<!-- generated:start -->
# Proof of Material derivative of the divergence

The record of the Lean proof of [[Material-Derivative-Divergence-Commutator]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.matDeriv_divVec`, in `AnalysisBase.Domains.TorusVectorCalculus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `add_apply`, `one_ne_zero`, `smul_apply`, `sum_apply`
- Mathlib.Analysis (41): `ContDiff.contDiffAt`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sum`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.fderivWithin`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `IsOpen.uniqueDiffOn`, `IsSymmSndFDerivAt.eq`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_piLp`, `contDiffOn_univ`, `contDiff_piLp`, `deriv_fun_sum`, `fderivWithin_of_isOpen`, `fderiv_fun_add`, `fderiv_fun_mul`, `fderiv_fun_sum`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (2): `Nat.cast_one`, `Set.mem_univ`
- Mathlib.Order (4): `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`, `le_trans`
- Mathlib.Topology (3): `IsOpen.mem_nhds`, `IsOpen.prod`, `isOpen_univ`

The proof also uses 254 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
