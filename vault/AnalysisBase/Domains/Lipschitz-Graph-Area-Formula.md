---
type: "theorem"
title: "The area formula on a Lipschitz graph"
summary: "For Lipschitz γ and Borel g ≥ 0, the surface integral of g over the graph of γ is the integral of g(γ(y), y) √(1 + |∇γ(y)|²) dy, also on the part of a boundary lying in a graph chart."
tags: ["analysis", "domains", "area-formula", "lipschitz-domains"]
aliases: []
lean: ["AnalysisBase.Domains.lintegral_surfaceHausdorff_range_graph", "AnalysisBase.Domains.lintegral_boundaryMeasure_ball_of_fits"]
challenge: "Challenges.AnalysisBase.Domains.LipschitzArea"
task: "LIPSCHITZ-GRAPH-AREA"
sources: ["evansgariepy2015", "evansPartialDifferentialEquations2010"]
authored_by: ["claude"]
---

## Statement

Let $\gamma:\mathbb R^n\to\mathbb R$ be Lipschitz, $e:\mathbb R^{n+1}\to\mathbb R\times\mathbb R^n$
a rigid motion, $X(y)=e^{-1}(\gamma(y),y)$, and $\mathcal H^n$ the normalized Hausdorff measure of
[[Boundary-Trace-Definitions]]. For every Borel $g:\mathbb R^{n+1}\to[0,\infty]$,
$$\int_{X(\mathbb R^n)} g\,d\mathcal H^n=\int_{\mathbb R^n} g(X(y))\sqrt{1+|\nabla\gamma(y)|^2}\,dy .$$
Here $\nabla\gamma(y)$ is read as $0$ at the points where $\gamma$ is not differentiable, which form
a Lebesgue null set (Rademacher).

Consequently, if a graph chart of [[Lipschitz-Boundary]] with motion $e$, function $\gamma$ and
radius $r$ fits $\Omega\subseteq\mathbb R^{n+1}$ at $x_0$, then, with $\sigma=\mathcal H^n\llcorner
\partial\Omega$ and $B=B_r(x_0)$,
$$\int_B g\,d\sigma=\int_{\mathbb R^n}(\mathbf 1_B\,g)(X(y))\sqrt{1+|\nabla\gamma(y)|^2}\,dy .$$

## Why it matters

It computes surface integrals on Lipschitz boundaries, and gives the outward normal and the
Gauss–Green theorem there ([[Lipschitz-Domain-Gauss-Green]]).

## Proof idea

At the points where $\gamma$ is differentiable, the graph map $y\mapsto(\gamma(y),y)$ is
differentiable with injective derivative $v\mapsto(D\gamma(y)v,v)$, whose Jacobian is
$\sqrt{1+|D\gamma(y)|^2}$ by the Gram determinant $\det(I+a\otimes a)=1+|a|^2$. TauCeti's area
formula applies on that set. The remaining set is null, and so is its image, since the graph map is
Lipschitz. The measure $\mathcal H^n$ is $\mu_{HE}^n$ ([[Surface-Measure-Euclidean-Hausdorff]]). In
a chart, the part of $\partial\Omega$ in $B$ is the part of $X(\mathbb R^n)$ in $B$.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed., §3.3.4.B, p. 124,
states the area of the graph of a Lipschitz $g$ over an open $U$, and §3.3, Theorem 3.9, p. 120, the
change of variables for integrals, from which the formula for Borel $g\ge0$ follows. The graph here
is over all of $\mathbb R^n$ and placed in $\mathbb R^{n+1}$ by a rigid motion, with the first
coordinate of the model space the height; integration over a part of the graph is the case of a $g$
vanishing elsewhere. The ambient dimension is $n+1$, and $n=0$ is included.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.LipschitzArea`

**Lean:** `AnalysisBase.Domains.lintegral_surfaceHausdorff_range_graph`, in `AnalysisBase.Domains.LipschitzArea`

```lean
AnalysisBase.Domains.lintegral_surfaceHausdorff_range_graph {n : ℕ}
  (e : AnalysisBase.Domains.Ambient (n + 1) ≃ᵃⁱ[ℝ] AnalysisBase.Domains.ChartSpace n)
  {γ : AnalysisBase.Domains.Ambient n → ℝ} {K : NNReal} (hγ : LipschitzWith K γ)
  {g : AnalysisBase.Domains.Ambient (n + 1) → ENNReal} (hg : Measurable g) :
  ∫⁻ (x : AnalysisBase.Domains.Ambient (n + 1)) in
      Set.range fun y => e.symm (WithLp.toLp 2 (γ y, y)),
      g x ∂AnalysisBase.Sobolev.surfaceHausdorff n =
    ∫⁻ (y : AnalysisBase.Domains.Ambient n),
      g (e.symm (WithLp.toLp 2 (γ y, y))) * ENNReal.ofReal √(1 + ‖gradient γ y‖ ^ 2)
```

**Proof record:** [[Lipschitz-Graph-Area-Formula.proof]]

## Lean dependencies

- [[Boundary-Trace-Definitions]]
- [[Lipschitz-Boundary]]
<!-- generated:end -->
