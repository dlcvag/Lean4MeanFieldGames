---
type: "theorem"
title: "Positive semidefinite Hessian of a C2 convex function on an open set or a ball"
summary: "A C2 function convex on an open set, or on a closed ball, has a positive semidefinite second derivative there."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen", "AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_closedBall"]
challenge: "Challenges.AnalysisBase.Convex.HessianTraceInequalities"
task: "CONVEX-HESSIAN-TRACE-INEQUALITIES"
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space and $U\subseteq E$ open with $f$ of class $C^2$ on $U$ and convex on $U$. Then $D^2f(x)(v,v)\ge0$ for every $x\in U$ and $v\in E$. If $f$ is $C^2$ on $E$ and convex on a closed ball $\bar B(c,r)$, $r>0$, then $D^2f(p)(v,v)\ge0$ for every $p\in\bar B(c,r)$, boundary included.

## Why it matters

It is the second-order necessary condition that makes the Hessian of a Hamiltonian in the momentum variable positive semidefinite, the first step for bounds on the Hessian in terms of its trace.

## Proof idea

For $x\in U$ and $v\in E$, $g(t)=f(x+tv)$ is convex on a neighborhood of $0$, so $g'$ is monotone there, and $g''(0)=D^2f(x)(v,v)$ is the limit of the nonnegative difference quotients of $g'$ from the right. On a closed ball, the open ball is covered by the first part, and the set where the continuous form $p\mapsto D^2f(p)(v,v)$ is nonnegative is closed and contains the open ball, whose closure is the closed ball.

## Fidelity

A project lemma: no printed source states this result, so the note lists no sources; it is the standard second-order consequence of convexity, recorded with the hypotheses the library's Hessian bounds need. The second derivative is `fderiv ℝ (fderiv ℝ f)`, which agrees with the Hessian where $f$ is $C^2$; on $U$ the hypothesis gives that at every point, so there is no junk value. The ball version assumes $C^2$ on the whole space, as the boundary points need the continuity of the Hessian. The existing `AnalysisBase.Convex.sndFDeriv_symm_and_nonneg_of_convexOn` is the case $U=E=\mathbb R^n$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.HessianTraceInequalities`

**Lean:** `AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen`, in `AnalysisBase.Convex.HessianTraceInequalities`

```lean
AnalysisBase.Convex.fderiv_fderiv_nonneg_of_convexOn_isOpen.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
  (hf : ContDiffOn ℝ 2 f U) (hconv : ConvexOn ℝ U f) {x : E} (hx : x ∈ U) (v : E) :
  0 ≤ ((fderiv ℝ (fderiv ℝ f) x) v) v
```

**Proof record:** [[Hessian-Nonneg-Of-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
