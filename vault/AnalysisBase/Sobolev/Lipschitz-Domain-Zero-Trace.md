---
type: "theorem"
title: "Functions of zero trace on Lipschitz domains"
summary: "On a bounded open set with Lipschitz boundary and 1 ≤ p < ∞, a function of W^{1,p}(Ω) lies in W^{1,p}_0(Ω) if and only if its trace vanishes."
tags: ["analysis", "sobolev-spaces", "traces", "lipschitz-domains", "boundary-values"]
aliases: []
lean: ["AnalysisBase.Sobolev.IsBoundaryTrace.mem_w1p0Submodule_iff"]
challenge: "Challenges.AnalysisBase.Sobolev.LipschitzTrace"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^{n+1}$ be a bounded open set with Lipschitz boundary ([[Lipschitz-Boundary]]),
$1\le p<\infty$ and $T$ a trace operator ([[Boundary-Trace-Definitions]],
[[Lipschitz-Domain-Trace]]). For
$u\in W^{1,p}(\Omega)$,
$$u\in W^{1,p}_0(\Omega)\iff Tu=0 .$$

The Sobolev spaces are those of [[Sobolev-Spaces-Open-Sets]].

## Why it matters

Homogeneous Dirichlet conditions can be read either as membership in $W^{1,p}_0(\Omega)$ or as a
vanishing trace; this makes the two readings interchangeable, and with
[[Lipschitz-Domain-Trace-Boundary-Inequality]] identifies the Sobolev-sense boundary inequalities
of [[Boundary-Inequality-Sobolev-Sense]] with inequalities for the trace.

## Proof idea

If $u\in W^{1,p}_0(\Omega)$, it is a limit of test functions on $\Omega$, whose traces vanish, and
$T$ is continuous. Conversely, a partition of unity splits $u$ into a piece with compact support in
$\Omega$, which lies in $W^{1,p}_0(\Omega)$, and pieces $\psi u$ supported in one chart, whose traces
$\psi\,Tu$ vanish. For such a piece the strip estimate
$\|u\|_{L^p(S_h)}\le h\|\nabla u\|_{L^p(S_h)}$ holds (Evans's estimate (9)), and the products with
cut-offs vanishing in the boundary layer of width $\sim1/m$ converge to $u$ in $W^{1,p}$ and lie in
$W^{1,p}_0(\Omega)$. The boundary is only Lipschitz, so the cut-off uses a smooth approximation of
the graph instead of the flattened coordinate.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 2, pp. 273–275, assumes
$\partial U$ of class $C^1$ and flattens the boundary; the same proof works for Lipschitz
boundaries in the chart coordinates.

The hypothesis $p<\infty$ is kept because the result fails at $p=\infty$. On $\Omega=(0,1)$ take
$u(x)=x(1-x)$, so that $u\in W^{1,\infty}(\Omega)$ and $Tu=0$. Every $\varphi\in C^\infty_c(0,1)$
has $\varphi'=0$ on an interval $(0,\delta)$, where $u'(x)=1-2x$ is close to $1$; hence
$\|u'-\varphi'\|_{L^\infty}\ge 1-2\delta$ for small $\delta$, so
$\|u'-\varphi'\|_{L^\infty}\ge\tfrac12$ for every test function, and $u$ is not in the
$W^{1,\infty}$-closure of $C^\infty_c(\Omega)$, which is $W^{1,\infty}_0(\Omega)$ here.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.LipschitzTrace`

**Lean:** `AnalysisBase.Sobolev.IsBoundaryTrace.mem_w1p0Submodule_iff`, in `AnalysisBase.Sobolev.LipschitzTraceTheorems`

```lean
AnalysisBase.Sobolev.IsBoundaryTrace.mem_w1p0Submodule_iff {n : ℕ}
  {Ω : TopologicalSpace.Opens (AnalysisBase.Domains.Ambient (n + 1))} (hb : Bornology.IsBounded ↑Ω)
  (hΩ : AnalysisBase.Domains.HasLipschitzBoundary ↑Ω) {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
  {T :
    ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p) →L[ℝ]
      ↥(MeasureTheory.Lp ℝ p (AnalysisBase.Sobolev.boundaryMeasure ↑Ω))}
  (hT : AnalysisBase.Sobolev.IsBoundaryTrace Ω p T)
  (u : ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume Ω p)) :
  u ∈ AnalysisBase.Sobolev.w1p0Submodule MeasureTheory.volume Ω p ↔ T u = 0
```

**Proof record:** [[Lipschitz-Domain-Zero-Trace.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
