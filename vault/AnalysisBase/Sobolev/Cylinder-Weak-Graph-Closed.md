---
type: "theorem"
title: "Closedness of the cylinder weak-derivative graph"
summary: "The cylinder weak-derivative graph is a closed subspace of the finite product of cylinder Lp spaces."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.Cylinder.weakGraph_isClosed"]
challenge: "Challenges.AnalysisBase.Sobolev.Cylinder"
task: "CYLINDER-WEAK-GRAPH-CLOSED"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $d\in\mathbb N$, $T\in\mathbb R$ and $1\le p\le\infty$. In the finite product
$J=L^p(\mu_{d,T})^{1+1+d}$ of [[Cylinder-Measure|cylinder $L^p$ classes]], storing a value, a
time derivative and $d$ spatial derivatives, the weak-derivative graph of
[[Cylinder-Sobolev-Space]] is a closed set.

## Why it matters

Closedness is what makes the graph a Banach space ([[Cylinder-Sobolev-Complete]]) and,
for $1<p<\infty$, a reflexive one ([[Cylinder-Sobolev-Reflexive]]). It is the cylinder analogue
of the first step in the standard proof that $W^{1,p}$ is complete.

## Proof idea

The graph is the intersection, over admissible tests, of the kernels of the residual
functionals $u\mapsto\int g\varphi+\int u\,\partial\varphi$, where the test and its derivative are
essentially bounded ([[Cylinder-Test-Function]]). Each residual is a continuous linear
functional on $J$ by Hölder's inequality, so its kernel is closed, and an intersection of closed
sets is closed.

## Fidelity

Brezis, Proposition 9.1, printed p. 264, proves that $W^{1,p}(\Omega)$ is a Banach space by
the same closed-graph argument. Here the domain is the periodic cylinder, the tests are those of
[[Cylinder-Weak-Derivatives]], and the norm is the finite-product maximum norm, equivalent to
but not equal to Brezis's sum norm. All real $T$ are allowed; when $T\le0$ the cylinder measure is zero and the statement holds trivially. The exponent condition `Fact (1 ≤ p)` includes $p=\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.Cylinder`

**Lean:** `AnalysisBase.Sobolev.Cylinder.weakGraph_isClosed`, in `AnalysisBase.Sobolev.Cylinder`

```lean
AnalysisBase.Sobolev.Cylinder.weakGraph_isClosed (d : ℕ) (T : ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
  IsClosed ↑(AnalysisBase.Sobolev.Cylinder.weakGraph d T p)
```

**Proof record:** [[Cylinder-Weak-Graph-Closed.proof]]

## Lean dependencies

- [[Cylinder-Measure]]
- [[Cylinder-Sobolev-Space]]
<!-- generated:end -->
