---
note: "Torus-Cell-Density-Transport-Rule"
lean_digest: "sha256:649b4c7ddc3b1007373586fa52374dd71564cdf7dadc00ba301574cb43b63b10"
---

<!-- generated:start -->
# Proof of Derivative of a density-weighted cell integral

The record of the Lean proof of [[Torus-Cell-Density-Transport-Rule]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.deriv_integral_cell_mul_matDeriv`, in `AnalysisBase.Domains.TorusVectorCalculus`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Torus-Cell-Transport-Rule]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_mul`, `add_apply`, `mul_add`, `neg_eq_zero`, `one_ne_zero`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (12): `ContDiff.differentiable`, `ContDiffAt.differentiableAt`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.mul`, `ContDiffOn.prodMk`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_piLp`, `deriv_fun_mul`, `fderiv_fun_mul`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.MeasureTheory (5): `MeasurableEquiv.measurable`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.setIntegral_congr_fun`, `measurableSet_Ioc`
- Mathlib.Topology (1): `IsOpen.mem_nhds`

The proof also uses 205 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
