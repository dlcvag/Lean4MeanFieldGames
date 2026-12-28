---
type: "definition"
title: "Open sets with Lipschitz or C¹ boundary"
summary: "Near each boundary point, after a rigid motion, the set is the region strictly above the graph of a Lipschitz (or C¹) function of the remaining coordinates."
tags: ["analysis", "domains"]
aliases: []
lean: ["AnalysisBase.Domains.Ambient", "AnalysisBase.Domains.ChartSpace", "AnalysisBase.Domains.graphRegion", "AnalysisBase.Domains.LipschitzChart", "AnalysisBase.Domains.LipschitzChart.mk", "AnalysisBase.Domains.LipschitzChart.motion", "AnalysisBase.Domains.LipschitzChart.graph", "AnalysisBase.Domains.LipschitzChart.lip", "AnalysisBase.Domains.LipschitzChart.radius", "AnalysisBase.Domains.LipschitzChart.lipschitz", "AnalysisBase.Domains.LipschitzChart.radius_pos", "AnalysisBase.Domains.LipschitzChart.Fits", "AnalysisBase.Domains.HasLipschitzBoundary", "AnalysisBase.Domains.HasC1Boundary"]
task: "LIPSCHITZ-BOUNDARY-CHARTS"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Write $\mathbb R^{n+1}$ for Euclidean space and $\mathbb R\times\mathbb R^n$ for the model space
with the Euclidean norm, the first coordinate being the normal one. For
$\varphi:\mathbb R^n\to\mathbb R$, the region above its graph is
$\{(t,y)\in\mathbb R\times\mathbb R^n:\varphi(y)< t\}$.

A **Lipschitz chart** consists of a rigid motion $m:\mathbb R^{n+1}\to\mathbb R\times\mathbb R^n$
(an affine isometric bijection: a rotation or reflection followed by a translation), a function
$\varphi:\mathbb R^n\to\mathbb R$ that is Lipschitz with a recorded constant, and a radius $r>0$.
It **fits** a set $\Omega\subseteq\mathbb R^{n+1}$ at a point $x$ if
$$m(\Omega\cap B_r(x))=\{\varphi(y)< t\}\cap m(B_r(x)).$$
A set $\Omega$ has a **Lipschitz boundary** if every point of its frontier has a chart that fits
$\Omega$ there, and a **$C^1$ boundary** if moreover the chart's function can be taken $C^1$.

## Why it matters

This is the class of domains on which extension, traces, Rellich compactness and the
Poincaré–Sobolev inequalities hold, and the setting of [[Lipschitz-Domain-Extension]],
[[Lipschitz-Domain-Density]], [[Lipschitz-Domain-Sobolev-Embedding]] and
[[Lipschitz-Domain-Rellich]].

## Behaviour

`AnalysisBase.Domains.HasC1Boundary.hasLipschitzBoundary` shows that a $C^1$ boundary is
Lipschitz; `exists_finite_chart_cover` that the frontier of a bounded set with Lipschitz boundary is
covered by finitely many chart balls with one Lipschitz constant;
`LipschitzChart.Fits.image_frontier_inter` that inside a fitting chart the frontier is the graph;
`hasLipschitzBoundary_halfSpace`, `hasC1Boundary_ball` that half-spaces and balls qualify; and
`HasLipschitzBoundary.image_affineIsometryEquiv` that the class is invariant under rigid motions.
All are in `AnalysisBase.Domains.LipschitzBoundary`.

## Fidelity

Evans, *Partial Differential Equations*, 2nd ed., Appendix C.1, p. 710, defines a $C^k$ boundary by
requiring, near each boundary point, that after relabelling and reorienting the coordinate axes
$U$ be the region above the graph of a $C^k$ function inside a ball. Evans and Gariepy, *Measure
Theory and Fine Properties of Functions*, revised ed., §4.2, Definition 4.4, p. 150, define a
Lipschitz boundary the same way with a Lipschitz function, inside a cube $Q(x,r)$ instead of a
ball. Balls and cubes give the same class, since a cube contains a ball with the same centre and
the identity of the two sides survives intersecting with a smaller set. Here the reorientation is
any rigid motion, which is the same class, and the normal coordinate is put first. The graph function is required to be globally Lipschitz, and in
the $C^1$ case also $C^1$; this loses nothing locally, since a $C^1$ function agrees near a point
with a globally Lipschitz $C^1$ one. The definition applies to any set; the results that use it
also assume $\Omega$ open and bounded. The chart's region is "strictly above" the graph, so $\Omega$
lies on one side of its boundary locally.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Domains.Ambient`, in `AnalysisBase.Spec.Domains.LipschitzBoundary`

```lean
AnalysisBase.Domains.Ambient (n : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->
