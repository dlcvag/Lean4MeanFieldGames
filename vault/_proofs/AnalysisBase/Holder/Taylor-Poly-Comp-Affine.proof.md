---
note: "Taylor-Poly-Comp-Affine"
lean_digest: "sha256:9472f592465eb2293f80d515baf0fc36d9d9344e6b0f38ebe272f70aee002b79"
---

<!-- generated:start -->
# Proof of Taylor polynomials and change of variables

The record of the Lean proof of [[Taylor-Poly-Comp-Affine]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Holder.taylorPoly_comp_affine`, in `AnalysisBase.Holder.TaylorJets`
- `AnalysisBase.Holder.taylorPoly_comp_smul`, in `AnalysisBase.Holder.TaylorJets`

## Prerequisites

### Used in the statement

- [[Taylor-Poly]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Finset.sum_congr`, `add_sub_add_left_eq_sub`, `add_zero`, `map_sub`, `smul_zero`
- Mathlib.Analysis (4): `ContinuousLinearEquiv.iteratedFDerivWithin_comp_right`, `iteratedFDerivWithin_univ`, `iteratedFDeriv_comp_add_left`, `uniqueDiffOn_univ`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Topology (1): `ContinuousLinearEquiv.smulLeft_apply_apply`

The proof also uses 113 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
