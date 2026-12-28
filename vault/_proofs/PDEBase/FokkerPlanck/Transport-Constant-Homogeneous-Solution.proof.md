---
note: "Transport-Constant-Homogeneous-Solution"
lean_digest: "sha256:f79d0f51baa24766472fd79e470f70fd523b2a4d12cc90ca671bf1eda889dd51"
---

<!-- generated:start -->
# Proof of Homogeneous constant-coefficient transport equation solution

The record of the Lean proof of [[Transport-Constant-Homogeneous-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.transport_homogeneous_solution`, in `PDEBase.FokkerPlanck.TransportConstant`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `map_neg`, `one_ne_zero`, `one_smul`, `sub_zero`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (17): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.smul`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.fun_sub`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.sub_const`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_id`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Topology (1): `ContinuousLinearMap.comp_id`

The proof also uses 149 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
