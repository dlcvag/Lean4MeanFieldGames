---
note: "Ito-Integral-Extension"
lean_digest: "sha256:c61846ca2585076c01a626b682586ae388ab64efc615b0cad093ce9e56e67db8"
---

<!-- generated:start -->
# Proof of The Itô integral extends the elementary integral isometrically

The record of the Lean proof of [[Ito-Integral-Extension]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.itoIntegralCLM_elementaryEmbedding`, in `AnalysisBase.Stochastic.ItoIsometry`
- `AnalysisBase.Stochastic.itoIntegral_elementary`, in `AnalysisBase.Stochastic.ItoIsometry`
- `AnalysisBase.Stochastic.norm_itoIntegralCLM`, in `AnalysisBase.Stochastic.ItoIsometry`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Ito-Class]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Integral]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Finset.sum_congr`, `Finsupp.sum.eq_1`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Pi.smul_apply`, `one_mul`, `smul_eq_mul`
- Mathlib.Analysis (2): `Continuous.norm`, `LinearMap.extendOfNorm_eq`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (1): `Set.range_comp`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (6): `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`
- Mathlib.Order (6): `Eq.le`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Probability (2): `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`
- Mathlib.Topology (8): `DenseRange.induction_on`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `continuous_subtype_val`, `isClosed_eq`

The proof also uses 138 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
