---
note: "Interval-H1-Hilbert-Space"
lean_digest: "sha256:0515a44c16ef00af1d203bd671bcfc659f6a4ad1e8d109aa9bd8c10a1b7cad3a"
---

<!-- generated:start -->
# Proof of Hilbert space structure of H¹(I)

The record of the Lean proof of [[Interval-H1-Hilbert-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Interval.h1Graph_isClosed`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.h1_complete`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.h1_separableSpace`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.H1.norm_eq`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.H1.inner_eq`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.H1.value_equivW1p`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.H1.weakDeriv_equivW1p`, in `AnalysisBase.Sobolev.IntervalBanach`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Interval-Sobolev-Space]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Interval-Sobolev-Completeness]]
- [[Interval-Sobolev-Separability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `conj_trivial`, `mul_comm`
- Mathlib.Analysis (3): `RCLike.inner_apply`, `WithLp.prod_inner_apply`, `WithLp.prod_norm_eq_of_L2`
- Mathlib.Basic (1): `ENNReal.ofNat_ne_top`
- Mathlib.MeasureTheory (6): `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.L2.inner_def`, `MeasureTheory.L2.integrable_inner`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (1): `Filter.Eventually.of_forall`
- Mathlib.Topology (5): `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.surjective`, `DenseRange.separableSpace`, `Function.Surjective.denseRange`, `IsClosed.preimage`

The proof also uses 106 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
