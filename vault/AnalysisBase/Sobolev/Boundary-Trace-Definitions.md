---
type: "definition"
title: "Surface measure and trace operators on the boundary"
summary: "The n-dimensional Hausdorff measure on ℝ^(n+1) normalized as in Evans–Gariepy, the surface measure H^n restricted to ∂Ω, and the property of a bounded linear operator W^{1,p}(Ω) → Lᵖ(∂Ω) of being a trace: it returns the boundary values of functions continuous up to the boundary."
tags: ["analysis", "sobolev-spaces", "boundary-values", "traces"]
aliases: []
lean: ["AnalysisBase.Sobolev.surfaceHausdorff", "AnalysisBase.Sobolev.boundaryMeasure", "AnalysisBase.Sobolev.IsBoundaryTrace"]
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\omega_n$ be the volume of the unit ball of $\mathbb R^n$ and $\mu_H^n$ Mathlib's
$n$-dimensional Hausdorff measure on $\mathbb R^{n+1}$, built from the gauge
$\operatorname{diam}^n$. The **$n$-dimensional Hausdorff measure** is
$$\mathcal H^n=\frac{\omega_n}{2^n}\,\mu_H^n,$$
the normalization of Evans and Gariepy, §2.1, Definition 2.1, and for $\Omega\subseteq\mathbb R^{n+1}$
the **surface measure** is $\sigma=\mathcal H^n\llcorner\partial\Omega$, with
$\partial\Omega$ the topological frontier.

For an open $\Omega$ and $1\le p\le\infty$, a continuous linear operator
$T:W^{1,p}(\Omega)\to L^p(\partial\Omega,\sigma)$ is a **trace operator** if
$Tu=f$ $\sigma$-almost everywhere on $\partial\Omega$ whenever $u\in W^{1,p}(\Omega)$ agrees
almost everywhere in $\Omega$ with a function $f$ continuous on $\overline\Omega$.

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

The Euclidean space $\mathbb R^{n+1}$ is the one of [[Lipschitz-Boundary]].

## Why it matters

These are the objects of Evans, *Partial Differential Equations*, §5.5, Theorem 1, and Evans and
Gariepy, §4.3, Theorem 4.6. Stating the trace as a property, rather than as one operator, lets every
result about traces be stated for any trace operator; on a bounded set with Lipschitz boundary
there is exactly one ([[Lipschitz-Domain-Trace]]).

## Behaviour

The boundedness in Evans's Theorem 1(ii) is the continuity of $T$. The normalization constant does
not change $L^p(\partial\Omega,\sigma)$ or its null sets, only its norm by a fixed factor; it is the
one for which $\mathcal H^n$ is Lebesgue measure on $\mathbb R^n$ (Evans and Gariepy, §2.2,
Theorem 2.5), which the Gauss–Green formula needs.

## Fidelity

Evans defines the trace for $\partial U$ of class $C^1$ with surface measure $dS$, and Evans and
Gariepy for Lipschitz $\partial U$ with $\mathcal H^{n-1}$ in $\mathbb R^n$; here the ambient
space is $\mathbb R^{n+1}$, so the boundary is $n$-dimensional. Both books state the defining
property for $u\in W^{1,p}(U)\cap C(\overline U)$; "$u\in C(\overline U)$" is read as "$u$ agrees
almost everywhere with a function continuous on $\overline U$", since Sobolev functions are classes.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.surfaceHausdorff`, in `AnalysisBase.Spec.Sobolev.LipschitzTrace`

```lean
AnalysisBase.Sobolev.surfaceHausdorff (n : ℕ) :
  MeasureTheory.Measure (AnalysisBase.Domains.Ambient (n + 1))
```

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
