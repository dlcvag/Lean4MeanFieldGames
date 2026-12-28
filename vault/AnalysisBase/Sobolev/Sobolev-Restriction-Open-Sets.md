---
type: "definition"
title: "Restriction of $W^{1,p}$ functions to a smaller open set"
summary: "For open U ⊆ Ω, the continuous linear map W^{1,p}(Ω) → W^{1,p}(U) restricting the value and the weak gradient."
tags: ["analysis", "sobolev-spaces", "interface"]
aliases: []
lean: ["AnalysisBase.Sobolev.w1p_restrictL"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $U\subseteq\Omega$ be open subsets of a finite-dimensional real inner product space with an
additive Haar measure, and $1\le p\le\infty$ (see [[Sobolev-Spaces-Open-Sets]]). The restriction
$W^{1,p}(\Omega)\to W^{1,p}(U)$ sends $u$ to the function whose value is $u|_U$ and whose weak
gradient is $(\nabla u)|_U$. It is linear and continuous, with norm at most $1$.

## Why it matters

Localizing to a smaller open set, such as $\Omega\cap V$ for a cut-off supported in $V$, is how
boundary inequalities in the Sobolev sense are restricted, and how chart-by-chart arguments on
Lipschitz domains start.

## Behaviour

The value of the restriction agrees almost everywhere on $U$ with the value of $u$, and likewise the
gradient. A test function on $\Omega$ restricted to $U$ need not be a test function on $U$, so the
restriction of a function of $W^{1,p}_0(\Omega)$ need not lie in $W^{1,p}_0(U)$.

## Fidelity

This is a restatement through the interface layer: `AnalysisBase.Sobolev.w1p_restrictL`, in
`AnalysisBase.Interface.Sobolev.Boundary`, is an abbreviation for TauCeti's `TauCeti.W1p.restrictL`,
from TauCeti at revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`
(`TauCeti/Analysis/Sobolev/W1p/Restriction.lean`). Nothing is defined here beyond the abbreviation.

Evans, *Partial Differential Equations*, 2nd ed., §5.2.2, p. 258, defines weak derivatives by
integration against test functions with compact support. A test function supported in $U$ is one
supported in $\Omega$, so the weak derivative of $u$ on $\Omega$ restricts to one on $U$. Evans uses
this without naming the map. The bound by $1$ holds for the norm of
[[Sobolev-Spaces-Open-Sets]].

The setting, any finite-dimensional real inner product space $E$ with any additive Haar measure
$\mu$ in place of $\mathbb R^n$ with Lebesgue measure, is the generalization the owner allowed on 25
November 2026 for the Sobolev spaces reached through the TauCeti interface, recorded in
`docs/SPEC_CHANGES.md` under "owner ruling on the setting of the TauCeti Sobolev spaces". Such an
$E$ is $\mathbb R^n$ with some inner product, and $\mu$ is a constant multiple of Lebesgue measure,
so nothing mathematical changes.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.w1p_restrictL`, in `AnalysisBase.Interface.Sobolev.Boundary`

```lean
AnalysisBase.Sobolev.w1p_restrictL.{u_1} {E : Type u_1} [MeasurableSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : MeasureTheory.Measure E}
  [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {U : TopologicalSpace.Opens E} (hU : U ≤ Omega) :
  ↥(AnalysisBase.Sobolev.W1p mu Omega p) →L[ℝ] ↥(AnalysisBase.Sobolev.W1p mu U p)
```

## Lean dependencies

- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
