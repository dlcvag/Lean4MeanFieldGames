---
type: "theorem"
title: "Finite surface measure of a Lipschitz boundary"
summary: "A bounded open set with Lipschitz boundary has boundary of finite n-dimensional Hausdorff measure."
tags: ["analysis", "geometric-measure-theory", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Sobolev.isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary
([[Lipschitz-Boundary]]). Then $\mathcal H^n(\partial\Omega)<\infty$, that is, the surface
measure of [[Boundary-Trace-Definitions]] is finite.

## Why it matters

Bounded functions on $\partial\Omega$ lie in every $L^p(\partial\Omega)$, and $L^p$ norms on the
boundary control $L^1$ norms; both are used to build and study the trace
([[Lipschitz-Domain-Trace]]).

## Proof idea

Under a Lipschitz map $\mathcal H^n$ grows at most by the $n$-th power of the Lipschitz constant
(Mathlib, `LipschitzWith.hausdorffMeasure_image_le`), and the graph map
$y\mapsto(\varphi(y),y)$ of a $K$-Lipschitz $\varphi$ is $(1+K)$-Lipschitz; so in each chart the
Hausdorff measure on the graph is at most a constant times Lebesgue measure on the parameters.
The trace inequality for $C^1$ functions follows ([[Lipschitz-Domain-Trace]]), and applied to a
smooth function equal to $1$ on $\overline\Omega$ it bounds $\mathcal H^n(\partial\Omega)$.

## Fidelity

Evans and Gariepy use $\mathcal H^{n-1}(\partial U)<\infty$ for Lipschitz $U\subseteq\mathbb R^n$
without stating it separately (§4.3 and §5.8, Theorem 5.16). The proof here avoids the area formula:
only the upper bound for the Hausdorff measure of a Lipschitz image is needed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.isFiniteMeasure_boundaryMeasure_of_hasLipschitzBoundary {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) :
  MeasureTheory.IsFiniteMeasure (AnalysisBase.Sobolev.boundaryMeasure ↑Ω)
```

**Proof record:** [[Lipschitz-Domain-Surface-Measure-Finite.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
<!-- generated:end -->
