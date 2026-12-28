---
type: "definition"
title: "The outward unit normal of a Lipschitz boundary"
summary: "In a graph chart the outward unit normal is (−1, ∇γ)/√(1 + |∇γ|²), rotated back; an outward unit normal of Ω is a Borel field agreeing with it almost everywhere on the boundary in every fitting chart."
tags: ["analysis", "domains", "lipschitz-domains", "normal"]
aliases: []
lean: ["AnalysisBase.Domains.graphNormal", "AnalysisBase.Domains.LipschitzChart.outwardNormal", "AnalysisBase.Domains.IsOutwardNormal"]
task: "LIPSCHITZ-NORMAL-DEFINITION"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

For $\gamma:\mathbb R^n\to\mathbb R$ and $y\in\mathbb R^n$ let
$$N_\gamma(y)=\frac{(-1,\nabla\gamma(y))}{\sqrt{1+|\nabla\gamma(y)|^2}}\in\mathbb R\times\mathbb R^n,$$
where $\nabla\gamma(y)=0$ if $\gamma$ is not differentiable at $y$. For a graph chart $c$ of
[[Lipschitz-Boundary]], with rigid motion $m$ and function $\gamma$, the **normal of the chart** at
$x\in\mathbb R^{n+1}$ is $L^{-1}N_\gamma((m x)')$, where $L$ is the linear part of $m$ and $(mx)'$
the last $n$ coordinates of $mx$.

A map $\nu:\mathbb R^{n+1}\to\mathbb R^{n+1}$ is an **outward unit normal** of
$\Omega\subseteq\mathbb R^{n+1}$ if it is Borel and, for every chart $c$ that fits $\Omega$ at a
point $x_0$, $\nu$ equals the normal of $c$ at $\sigma$-almost every point of $B_r(x_0)$, where $r$
is the radius of $c$ and $\sigma$ the surface measure of [[Boundary-Trace-Definitions]].

## Why it matters

It is the normal in the Gauss–Green theorem on Lipschitz domains ([[Lipschitz-Domain-Gauss-Green]]).

## Behaviour

The chart places $\Omega$ above the graph, $\gamma(y)<t$, so the first component $-1$ makes the
normal point out of $\Omega$. The normal of a chart has length one everywhere. Only the values of
$\nu$ at $\sigma$-almost every point of $\partial\Omega$ matter. That such a $\nu$ exists and is
unique almost everywhere on a bounded Lipschitz domain is [[Lipschitz-Domain-Outward-Normal]]; on a
set with no fitting chart the property says only that $\nu$ is Borel.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., Appendix C.1, defines the outward unit normal of a
$C^1$ boundary, and Evans and Gariepy, §4.3 and §5.8, use the unit outer normal of a Lipschitz
boundary, defined almost everywhere. Both books write the graph with the last coordinate as the
height; here it is the first. The definition as a property of a Borel field, tested in all charts,
is the formal reading of "the" normal.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.graphNormal`, in `AnalysisBase.Spec.Domains.OutwardNormal`

```lean
AnalysisBase.Domains.graphNormal {n : ℕ} (γ : AnalysisBase.Domains.Ambient n → ℝ)
  (y : AnalysisBase.Domains.Ambient n) : AnalysisBase.Domains.ChartSpace n
```

## Lean dependencies

- [[Lipschitz-Boundary]]
<!-- generated:end -->
