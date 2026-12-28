---
note: "Brownian-Motion-Increment-Second-Moment"
lean_digest: "sha256:9b7db95157a6a17166d927bba420031e9bdb7528f0f2675b3f8308afa04495bb"
---

<!-- generated:start -->
# Proof of Mean square increment of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Increment-Second-Moment]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_sq`, in `AnalysisBase.Stochastic.BrownianMotion`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Finset.sum_congr`, `Finset.sum_const`, `abs_of_nonneg`, `nsmul_eq_mul`, `sq_abs`, `sub_nonneg`
- Mathlib.Analysis (1): `EuclideanSpace.norm_sq_eq`
- Mathlib.Data (1): `Fintype.card_fin`
- Mathlib.MeasureTheory (2): `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.integral_finsetSum`
- Mathlib.Probability (8): `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.memLp`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.memLp_id_gaussianReal'`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (2): `Real.dist_eq`, `coe_nndist`

The proof also uses 129 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
