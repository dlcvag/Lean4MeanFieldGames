---
type: "definition"
title: "The transition density of Brownian motion"
summary: "p(t, x, y) = (2πt)^(−n/2) exp(−|x − y|²/(2t)) for x, y in ℝⁿ and t > 0, the density that gives the finite-dimensional laws of n-dimensional Brownian motion (Øksendal, Section 2.2)."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["p(t,x,y)", "Gaussian transition density", "Oksendal (2.2.1)"]
lean: ["AnalysisBase.Stochastic.transitionDensity"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

For $n\in\mathbb N$, $t\in\mathbb R$ and $x,y\in\mathbb R^n$,
$$
p(t,x,y)=(2\pi t)^{-n/2}\exp\Bigl(-\frac{|x-y|^2}{2t}\Bigr).
$$
It is meant for $t>0$.

## Why it matters

Øksendal defines the finite-dimensional laws of $n$-dimensional Brownian motion started at $x$, (2.2.1) and (2.2.2), as products of these densities, and the same density reappears with the generator of Brownian motion and the heat equation in later chapters.

## Behaviour

In Lean, $p(t,x,y)$ is `transitionDensity n t x y`, with `t : ℝ` and `x y : EuclideanSpace ℝ (Fin n)`, and $|x-y|$ is the Euclidean norm.

For $t>0$ it is positive and smooth, and integrates to $1$ in $y$; that integral, the law of $B_t$ and the joint laws (2.2.2) are the theorems of [[Brownian-Motion-Transition-Density]] and [[Brownian-Motion-Finite-Dimensional-Laws]].

For $t\le0$ the value is a junk value of Lean's conventions: the real power of a non-positive base and division by $0$ give a number that means nothing. Every theorem that uses the density assumes $t>0$.

## Fidelity

Øksendal (6th edition), Section 2.2, printed p. 12: "Fix $x\in\mathbb R^n$ and define $p(t,x,y)=(2\pi t)^{-n/2}\cdot\exp\bigl(-\frac{|x-y|^2}{2t}\bigr)$ for $y\in\mathbb R^n$, $t>0$." The formula is the same. The book adds the convention $p(0,x,y)\,dy=\delta_x(y)$, the unit point mass at $x$. It is a measure, not a value of the function, so it is not part of this definition: the statements that use the density take times $t>0$, and their notes explain how the case $t=0$ reduces to them.

The normalization is the probabilists' one, with variance $t$ in each coordinate. The heat kernel of the library's PDE part is $\Phi(z,s)=(4\pi s)^{-n/2}\exp(-|z|^2/(4s))$, so $p(t,x,y)=\Phi(x-y,t/2)$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.transitionDensity`, in `AnalysisBase.Spec.Stochastic.TransitionDensity`

```lean
AnalysisBase.Stochastic.transitionDensity (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
