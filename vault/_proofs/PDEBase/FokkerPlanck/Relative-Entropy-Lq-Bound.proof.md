---
note: "Relative-Entropy-Lq-Bound"
lean_digest: "sha256:12895a9bd5f857399409308486b4dd1c50c5a3d5fba6d8b5ffe0d31d6580a292"
---

<!-- generated:start -->
# Proof of Integrability of a Fokker–Planck solution relative to another

The record of the Lean proof of [[Relative-Entropy-Lq-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.relativeEntropy_rho_lp_bound`, in `PDEBase.FokkerPlanck.RelativeEntropyIntegral`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Relative-Entropy-Interpolation]]
- [[Relative-Entropy-Power-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `lt_div_iff₀`
- Mathlib.Analysis (7): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.prodMk`, `ContDiffOn.comp`, `contDiffOn_univ`, `contDiff_const`, `contDiff_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (3): `LT.lt.le`, `le_of_not_gt`, `lt_of_not_ge`

The proof also uses 158 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
